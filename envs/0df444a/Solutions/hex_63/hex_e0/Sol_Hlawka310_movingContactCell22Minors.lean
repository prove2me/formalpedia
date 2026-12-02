-- Prove2me | solution 1 for Hlawka310.movingContactCell22Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:36:05.181055+00:00
-- url     : https://prove2.me/submissions/10b15c75-631a-40c2-a130-fef92af68b06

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

private def minor310Cell22Weight0Corner0 : MinorBoxPowers := ⟨⟨(4984255501846,4988606450340),(4984255501846,4988606450340)⟩,⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(7572683080904,7579751784113),(7572683080904,7579751784113)⟩,⟨(46885368618039,46902258078147),(46902927488436,46919827368927)⟩⟩
private theorem minor310Cell22Weight0Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1256027/8000000 : ℝ)≤minorWeight p (60301/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (60301/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1256027/8000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight0Corner0.range
    (RatInterval.point (60301/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight0Corner1 : MinorBoxPowers := ⟨⟨(4984255501846,4988606450340),(4984255501846,4988606450340)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(7848403403858,7854786775873),(7848403403858,7854786775873)⟩,⟨(49951838290291,49970570320305),(49970012909014,49988755993364)⟩⟩
private theorem minor310Cell22Weight0Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1256027/8000000 : ℝ)≤minorWeight p (60301/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (60301/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1256027/8000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight0Corner1.range
    (RatInterval.point (60301/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight0Corner2 : MinorBoxPowers := ⟨⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(8129757258478,8135407875615),(8129757258478,8135407875615)⟩,⟨(50232509865747,50251412780094),(50248857286157,50267770164775)⟩⟩
private theorem minor310Cell22Weight0Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1256027/8000000 : ℝ)≤minorWeight p (64001/75000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (64001/75000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1256027/8000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight0Corner2.range
    (RatInterval.point (64001/75000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight0Corner3 : MinorBoxPowers := ⟨⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(8425760573670,8430605119768),(8425760573670,8430605119768)⟩,⟨(53384633003549,53405479716511),(53401551834693,53422409100367)⟩⟩
private theorem minor310Cell22Weight0Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1256027/8000000 : ℝ)≤minorWeight p (64001/75000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (64001/75000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1256027/8000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight0Corner3.range
    (RatInterval.point (64001/75000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight0 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(60301/75000:ℚ), (64001/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1256027/8000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight0Corner0Sound p hp) (minor310Cell22Weight0Corner1Sound p hp) (minor310Cell22Weight0Corner2Sound p hp) (minor310Cell22Weight0Corner3Sound p hp)


private def minor310Cell22Weight1Corner0 : MinorBoxPowers := ⟨⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(9646104744630,9647271117011),(9646104744630,9647271117011)⟩,⟨(47158907643119,47175959609876),(47174686844501,47191748196825)⟩⟩
private theorem minor310Cell22Weight1Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1939277003/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (64001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64001/75000:ℚ))
  have h0 : (((1939277003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight1Corner1 : MinorBoxPowers := ⟨⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(9997318057933,9997327056539),(9997318057933,9997327056539)⟩,⟨(50232509865747,50251412780094),(50248857286157,50267770164775)⟩⟩
private theorem minor310Cell22Weight1Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1939277003/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (64001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64001/75000:ℚ))
  have h0 : (((1939277003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight1Corner2 : MinorBoxPowers := ⟨⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(9529024591886,9529600682208),(9529024591886,9529600682208)⟩,⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(9997318057933,9997327056539),(9997318057933,9997327056539)⟩,⟨(50232509865747,50251412780094),(50248857286157,50267770164775)⟩⟩
private theorem minor310Cell22Weight1Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1939277003/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (64001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (64001/75000:ℚ))
  have h0 : (((1939277003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (64001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight1Corner3 : MinorBoxPowers := ⟨⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(10486093907517,10486718419671),(10486093907517,10486718419671)⟩,⟨(6027713257971,6031538196879),(6027713257971,6031538196879)⟩,⟨(10360084946627,10361318998443),(10360084946627,10361318998443)⟩,⟨(53384633003549,53405479716511),(53401551834693,53422409100367)⟩⟩
private theorem minor310Cell22Weight1Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1939277003/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (64001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (64001/75000:ℚ))
  have h0 : (((1939277003/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (64001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight1 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(60301/75000:ℚ), (64001/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1939277003/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(60301/75000:ℚ), (64001/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight1Corner0Sound p hp) (minor310Cell22Weight1Corner1Sound p hp) (minor310Cell22Weight1Corner2Sound p hp) (minor310Cell22Weight1Corner3Sound p hp)


private theorem minor310Cell22Weight2First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (1978/9375 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (1978/9375 : ℝ)
  have h2 : (⟨(1978/9375:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1978/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7730302693/5000000000000:ℚ), (70101122893/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4937/37500:ℚ) (15460605386,15586505894)) (right:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(21711925377467/2500000000000:ℚ), (1088544547867/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) (right:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(43431581057627/5000000000000:ℚ), (87153664952253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(103193436592921/10000000000000:ℚ), (51943584311543/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4354136221/625000000000:ℚ), (70101122893/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) (right:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(36470244987/1250000000000:ℚ), (9183247099/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(102899572685753/10000000000000:ℚ), (10359540666319/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (102899572685753/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight2Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1978/9375 : ℝ)^p+(197/100 : ℝ)^p) (1978/9375 : ℝ) := by
  let v0 : ℝ := (1978/9375 : ℝ)
  have h0 : (⟨(1978/9375:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1978/9375:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(4354136221/625000000000:ℚ), (70101122893/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) (right:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(21711925377467/2500000000000:ℚ), (1088544547867/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) (right:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21729341922351/2500000000000:ℚ), (87153664952253/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(103257832815011/10000000000000:ℚ), (51943584311543/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(36470244987/1250000000000:ℚ), (9183247099/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(102963968907843/10000000000000:ℚ), (10359540666319/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (102963968907843/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight2Data : MinorBoxPowers := ⟨⟨(69666179536,70101122893),(69666179536,70101122893)⟩,⟨(69666179536,70101122893),(69666179536,70101122893)⟩,⟨(86847701509868,87083563829360),(86847701509868,87083563829360)⟩,⟨(244919828067,247987565882),(244919828067,247987565882)⟩,⟨(383905592845931,384232165140440),(385669084847019,385997569628969)⟩⟩

private theorem minor310Cell22Weight2 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(3229799/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight2First p hp y hy)
  have boundY : minorWeight p (1978/9375 : ℝ) y (197/100 : ℝ)≤minorWeight p (1978/9375 : ℝ) (1978/9375 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (1978/9375 : ℝ) y,minorWeight_swap p (1978/9375 : ℝ) (1978/9375 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1978/9375 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (1978/9375:ℚ)) (RatInterval.point_contains (1978/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell22Weight2Data.range (RatInterval.point (1978/9375:ℚ)) (RatInterval.point (1978/9375:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((3229799/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight3First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4937/37500 : ℝ)^p) (1978/9375 : ℝ) := by
  let v0 : ℝ := (4937/37500 : ℝ)
  have h0 : (⟨(4937/37500:ℚ), (4937/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4937/37500:ℚ)
  let v2 : ℝ := (1978/9375 : ℝ)
  have h2 : (⟨(1978/9375:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1978/9375:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(21711925377467/2500000000000:ℚ), (95835707427739/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) (right:=powerIntervalFromScaled (203/100:ℚ) (95564670971480,95835707427739)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7730302693/5000000000000:ℚ), (7793252947/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4937/37500:ℚ) (15460605386,15586505894)) (right:=powerIntervalFromScaled (4937/37500:ℚ) (15460605386,15586505894)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(43431581057627/5000000000000:ℚ), (95851293933633/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(103193436592921/10000000000000:ℚ), (114254742368891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4354136221/625000000000:ℚ), (70101122893/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) (right:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(36470244987/1250000000000:ℚ), (9183247099/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(102899572685753/10000000000000:ℚ), (22792596081799/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (102899572685753/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight3Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1978/9375 : ℝ)^p+(4937/37500 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (1978/9375 : ℝ)
  have h0 : (⟨(1978/9375:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1978/9375:ℚ)
  let v2 : ℝ := (4937/37500 : ℝ)
  have h2 : (⟨(4937/37500:ℚ), (4937/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4937/37500:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4354136221/625000000000:ℚ), (70101122893/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) (right:=powerIntervalFromScaled (1978/9375:ℚ) (69666179536,70101122893)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(7730302693/5000000000000:ℚ), (7793252947/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4937/37500:ℚ) (15460605386,15586505894)) (right:=powerIntervalFromScaled (4937/37500:ℚ) (15460605386,15586505894)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(42563392461/5000000000000:ℚ), (85687628787/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(101130620487/10000000000000:ℚ), (20427930703/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(21711925377467/2500000000000:ℚ), (1088544547867/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) (right:=powerIntervalFromScaled (197/100:ℚ) (86847701509868,87083563829360)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(363718173923327/10000000000000:ℚ), (182527149786339/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-364953168952191/10000000000000:ℚ), (-90904008567453/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-90904008567453/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight3Data : MinorBoxPowers := ⟨⟨(69666179536,70101122893),(69666179536,70101122893)⟩,⟨(86847701509868,87083563829360),(86847701509868,87083563829360)⟩,⟨(15460605386,15586505894),(15460605386,15586505894)⟩,⟨(3511686309881,3524040002505),(3511686309881,3524040002505)⟩,⟨(383502261544623,383828396696120),(385262696969985,385590740861646)⟩⟩

private theorem minor310Cell22Weight3 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4937/37500 : ℝ)^p) : minorWeight p x y z≤(11486373/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4937/37500:ℚ), (1978/9375:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4937/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight3First p hp y hy)
  have boundY : minorWeight p (1978/9375 : ℝ) y (4937/37500 : ℝ)≤minorWeight p (1978/9375 : ℝ) (197/100 : ℝ) (4937/37500 : ℝ) := by
    rw [minorWeight_swap p (1978/9375 : ℝ) y,minorWeight_swap p (1978/9375 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(1978/9375 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (1978/9375:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (4937/37500:ℚ))
  have exactUpper : ((minor310Cell22Weight3Data.range (RatInterval.point (1978/9375:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (4937/37500:ℚ))).hi:ℝ)≤
      (((11486373/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight4Corner0 : MinorBoxPowers := ⟨⟨(14215552807172,14221828147446),(14215552807172,14221828147446)⟩,⟨(14215552807172,14221828147446),(14215552807172,14221828147446)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(12997326812492,13008804473906),(12997326812492,13008804473906)⟩,⟨(138778499009217,138863612318782),(138917046700556,139002277312949)⟩⟩
private theorem minor310Cell22Weight4Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (849310397/10000000000 : ℝ)≤minorWeight p (83749/75000 : ℝ) (83749/75000 : ℝ) (91949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (83749/75000:ℚ))
    (RatInterval.point_contains (83749/75000:ℚ)) (RatInterval.point_contains (91949/75000:ℚ))
  have h0 : (((849310397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight4Corner0.range
    (RatInterval.point (83749/75000:ℚ)) (RatInterval.point (83749/75000:ℚ))
    (RatInterval.point (91949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight4Corner1 : MinorBoxPowers := ⟨⟨(14215552807172,14221828147446),(14215552807172,14221828147446)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(14522724108561,14540980883925),(14522724108561,14540980883925)⟩,⟨(163887150231712,163994019682679),(164084551628665,164191595874973)⟩⟩
private theorem minor310Cell22Weight4Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (849310397/10000000000 : ℝ)≤minorWeight p (83749/75000 : ℝ) (91949/75000 : ℝ) (91949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (83749/75000:ℚ))
    (RatInterval.point_contains (91949/75000:ℚ)) (RatInterval.point_contains (91949/75000:ℚ))
  have h0 : (((849310397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight4Corner1.range
    (RatInterval.point (83749/75000:ℚ)) (RatInterval.point (91949/75000:ℚ))
    (RatInterval.point (91949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight4Corner2 : MinorBoxPowers := ⟨⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(14215552807172,14221828147446),(14215552807172,14221828147446)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(14522724108561,14540980883925),(14522724108561,14540980883925)⟩,⟨(163887150231712,163994019682679),(164084551628665,164191595874973)⟩⟩
private theorem minor310Cell22Weight4Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (849310397/10000000000 : ℝ)≤minorWeight p (91949/75000 : ℝ) (83749/75000 : ℝ) (91949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (91949/75000:ℚ))
    (RatInterval.point_contains (83749/75000:ℚ)) (RatInterval.point_contains (91949/75000:ℚ))
  have h0 : (((849310397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight4Corner2.range
    (RatInterval.point (91949/75000:ℚ)) (RatInterval.point (83749/75000:ℚ))
    (RatInterval.point (91949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight4Corner3 : MinorBoxPowers := ⟨⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(19146639549480,19162250111772),(19146639549480,19162250111772)⟩,⟨(16227145672037,16253616963095),(16227145672037,16253616963095)⟩,⟨(190669076074516,190800141479324),(190931297803434,191062604666074)⟩⟩
private theorem minor310Cell22Weight4Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (849310397/10000000000 : ℝ)≤minorWeight p (91949/75000 : ℝ) (91949/75000 : ℝ) (91949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (91949/75000:ℚ))
    (RatInterval.point_contains (91949/75000:ℚ)) (RatInterval.point_contains (91949/75000:ℚ))
  have h0 : (((849310397/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight4Corner3.range
    (RatInterval.point (91949/75000:ℚ)) (RatInterval.point (91949/75000:ℚ))
    (RatInterval.point (91949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight4 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(83749/75000:ℚ), (91949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(83749/75000:ℚ), (91949/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(83749/75000:ℚ), (91949/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (849310397/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(83749/75000:ℚ), (91949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight4Corner0Sound p hp) (minor310Cell22Weight4Corner1Sound p hp) (minor310Cell22Weight4Corner2Sound p hp) (minor310Cell22Weight4Corner3Sound p hp)


private def minor310Cell22Weight5Corner0 : MinorBoxPowers := ⟨⟨(4661888157710,4666348670904),(4661888157710,4666348670904)⟩,⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(7252066387918,7259889662038),(7252066387918,7259889662038)⟩,⟨(46016381336392,46032757020382),(46037931241106,46054319620179)⟩⟩
private theorem minor310Cell22Weight5Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1491527153/10000000000 : ℝ)≤minorWeight p (59051/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59051/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1491527153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight5Corner0.range
    (RatInterval.point (59051/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight5Corner1 : MinorBoxPowers := ⟨⟨(4661888157710,4666348670904),(4661888157710,4666348670904)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(7789899159030,7796430698520),(7789899159030,7796430698520)⟩,⟨(52184235070274,52204336280058),(52207556783359,52227672416142)⟩⟩
private theorem minor310Cell22Weight5Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1491527153/10000000000 : ℝ)≤minorWeight p (59051/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59051/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1491527153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight5Corner1.range
    (RatInterval.point (59051/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight5Corner2 : MinorBoxPowers := ⟨⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(8168584201212,8174131113034),(8168584201212,8174131113034)⟩,⟨(51640528385498,51660294038502),(51660190960865,51679968725738)⟩⟩
private theorem minor310Cell22Weight5Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1491527153/10000000000 : ℝ)≤minorWeight p (65251/75000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65251/75000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1491527153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight5Corner2.range
    (RatInterval.point (65251/75000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight5Corner3 : MinorBoxPowers := ⟨⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(8774388401284,8778239024296),(8774388401284,8778239024296)⟩,⟨(58093845209674,58117676087638),(58115141523777,58138986104842)⟩⟩
private theorem minor310Cell22Weight5Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1491527153/10000000000 : ℝ)≤minorWeight p (65251/75000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65251/75000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1491527153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight5Corner3.range
    (RatInterval.point (65251/75000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight5 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59051/75000:ℚ), (65251/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1491527153/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight5Corner0Sound p hp) (minor310Cell22Weight5Corner1Sound p hp) (minor310Cell22Weight5Corner2Sound p hp) (minor310Cell22Weight5Corner3Sound p hp)


private def minor310Cell22Weight6Corner0 : MinorBoxPowers := ⟨⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(9299590271403,9301856612716),(9299590271403,9301856612716)⟩,⟨(45499893437900,45515965564836),(45517963387698,45534046111949)⟩⟩
private theorem minor310Cell22Weight6Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (230644873/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (65251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65251/75000:ℚ))
  have h0 : (((230644873/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight6Corner1 : MinorBoxPowers := ⟨⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(9989272927122,9989308904765),(9989272927122,9989308904765)⟩,⟨(51640528385498,51660294038502),(51660190960865,51679968725738)⟩⟩
private theorem minor310Cell22Weight6Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (230644873/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (65251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65251/75000:ℚ))
  have h0 : (((230644873/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight6Corner2 : MinorBoxPowers := ⟨⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(9073511119307,9074616674488),(9073511119307,9074616674488)⟩,⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(9989272927122,9989308904765),(9989272927122,9989308904765)⟩,⟨(51640528385498,51660294038502),(51660190960865,51679968725738)⟩⟩
private theorem minor310Cell22Weight6Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (230644873/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (65251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (65251/75000:ℚ))
  have h0 : (((230644873/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (65251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight6Corner3 : MinorBoxPowers := ⟨⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(10988162473142,10989461737639),(10988162473142,10989461737639)⟩,⟨(6411604125616,6415176300290),(6411604125616,6415176300290)⟩,⟨(10727567253443,10730104305715),(10727567253443,10730104305715)⟩,⟨(58093845209674,58117676087638),(58115141523777,58138986104842)⟩⟩
private theorem minor310Cell22Weight6Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (230644873/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (65251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (65251/75000:ℚ))
  have h0 : (((230644873/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (65251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight6 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59051/75000:ℚ), (65251/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (230644873/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59051/75000:ℚ), (65251/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight6Corner0Sound p hp) (minor310Cell22Weight6Corner1Sound p hp) (minor310Cell22Weight6Corner2Sound p hp) (minor310Cell22Weight6Corner3Sound p hp)


private theorem minor310Cell22Weight7First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (18199/75000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (18199/75000 : ℝ)
  have h2 : (⟨(18199/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18199/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1606035573/2500000000000:ℚ), (21896071253/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7499/75000:ℚ) (6424142292,6483587610)) (right:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(827012197619/100000000000:ℚ), (82920730983043/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) (right:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1292306936003/156250000000:ℚ), (20757552834827/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4912834047909/500000000000:ℚ), (12371501489557/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(21772391887/2000000000000:ℚ), (21896071253/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) (right:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(455913886113/10000000000000:ℚ), (458941653463/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(97797739304717/10000000000000:ℚ), (98516098030343/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (97797739304717/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight7Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18199/75000 : ℝ)^p+(97/50 : ℝ)^p) (18199/75000 : ℝ) := by
  let v0 : ℝ := (18199/75000 : ℝ)
  have h0 : (⟨(18199/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18199/75000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(21772391887/2000000000000:ℚ), (21896071253/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) (right:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(827012197619/100000000000:ℚ), (82920730983043/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) (right:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16562016344267/2000000000000:ℚ), (20757552834827/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19675675416989/2000000000000:ℚ), (12371501489557/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(455913886113/10000000000000:ℚ), (458941653463/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(48959717715741/5000000000000:ℚ), (98516098030343/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (48959717715741/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight7Data : MinorBoxPowers := ⟨⟨(108861959435,109480356265),(108861959435,109480356265)⟩,⟨(108861959435,109480356265),(108861959435,109480356265)⟩,⟨(82701219761900,82920730983043),(82701219761900,82920730983043)⟩,⟨(341827695912,345722271332),(341827695912,345722271332)⟩,⟨(354117689473662,354412249986784),(355708901608774,356005157765767)⟩⟩

private theorem minor310Cell22Weight7 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(9762921/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight7First p hp y hy)
  have boundY : minorWeight p (18199/75000 : ℝ) y (97/50 : ℝ)≤minorWeight p (18199/75000 : ℝ) (18199/75000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (18199/75000 : ℝ) y,minorWeight_swap p (18199/75000 : ℝ) (18199/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18199/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (18199/75000:ℚ)) (RatInterval.point_contains (18199/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell22Weight7Data.range (RatInterval.point (18199/75000:ℚ)) (RatInterval.point (18199/75000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((9762921/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight8First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(7499/75000 : ℝ)^p) (18199/75000 : ℝ) := by
  let v0 : ℝ := (7499/75000 : ℝ)
  have h0 : (⟨(7499/75000:ℚ), (7499/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7499/75000:ℚ)
  let v2 : ℝ := (18199/75000 : ℝ)
  have h2 : (⟨(18199/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18199/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(827012197619/100000000000:ℚ), (50215081483503/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) (right:=powerIntervalFromScaled (103/50:ℚ) (100140256284963,100430162967006)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1606035573/2500000000000:ℚ), (648358761/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7499/75000:ℚ) (6424142292,6483587610)) (right:=powerIntervalFromScaled (7499/75000:ℚ) (6424142292,6483587610)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1292306936003/156250000000:ℚ), (12554580819327/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4912834047909/500000000000:ℚ), (119720482693103/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(21772391887/2000000000000:ℚ), (21896071253/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) (right:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(455913886113/10000000000000:ℚ), (458941653463/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(97797739304717/10000000000000:ℚ), (11926456880699/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (97797739304717/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight8Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18199/75000 : ℝ)^p+(7499/75000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (18199/75000 : ℝ)
  have h0 : (⟨(18199/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18199/75000:ℚ)
  let v2 : ℝ := (7499/75000 : ℝ)
  have h2 : (⟨(7499/75000:ℚ), (7499/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (7499/75000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(21772391887/2000000000000:ℚ), (21896071253/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) (right:=powerIntervalFromScaled (18199/75000:ℚ) (108861959435,109480356265)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1606035573/2500000000000:ℚ), (648358761/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7499/75000:ℚ) (6424142292,6483587610)) (right:=powerIntervalFromScaled (7499/75000:ℚ) (6424142292,6483587610)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(115286101727/10000000000000:ℚ), (927711551/80000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(136959888851/10000000000000:ℚ), (138229021099/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(827012197619/100000000000:ℚ), (82920730983043/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) (right:=powerIntervalFromScaled (97/50:ℚ) (82701219761900,82920730983043)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(346352708362837/10000000000000:ℚ), (347603704280917/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-173733372196033/5000000000000:ℚ), (-173107239670869/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-173107239670869/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight8Data : MinorBoxPowers := ⟨⟨(108861959435,109480356265),(108861959435,109480356265)⟩,⟨(82701219761900,82920730983043),(82701219761900,82920730983043)⟩,⟨(6424142292,6483587610),(6424142292,6483587610)⟩,⟨(4073458404226,4085753241584),(4073458404226,4085753241584)⟩,⟨(353380276208694,353674051477202),(354966111384813,355261575794874)⟩⟩

private theorem minor310Cell22Weight8 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(7499/75000 : ℝ)^p) : minorWeight p x y z≤(23123833/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(7499/75000:ℚ), (18199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(7499/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight8First p hp y hy)
  have boundY : minorWeight p (18199/75000 : ℝ) y (7499/75000 : ℝ)≤minorWeight p (18199/75000 : ℝ) (97/50 : ℝ) (7499/75000 : ℝ) := by
    rw [minorWeight_swap p (18199/75000 : ℝ) y,minorWeight_swap p (18199/75000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(18199/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (18199/75000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (7499/75000:ℚ))
  have exactUpper : ((minor310Cell22Weight8Data.range (RatInterval.point (18199/75000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (7499/75000:ℚ))).hi:ℝ)≤
      (((23123833/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight9Corner0 : MinorBoxPowers := ⟨⟨(12406755693234,12410113226345),(12406755693234,12410113226345)⟩,⟨(12406755693234,12410113226345),(12406755693234,12410113226345)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(11743647241779,11750004265431),(11743647241779,11750004265431)⟩,⟨(132946801779014,133027007295287),(133079878237795,133160195091859)⟩⟩
private theorem minor310Cell22Weight9Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (759038017/10000000000 : ℝ)≤minorWeight p (80249/75000 : ℝ) (80249/75000 : ℝ) (95449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (80249/75000:ℚ))
    (RatInterval.point_contains (80249/75000:ℚ)) (RatInterval.point_contains (95449/75000:ℚ))
  have h0 : (((759038017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight9Corner0.range
    (RatInterval.point (80249/75000:ℚ)) (RatInterval.point (80249/75000:ℚ))
    (RatInterval.point (95449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight9Corner1 : MinorBoxPowers := ⟨⟨(12406755693234,12410113226345),(12406755693234,12410113226345)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(14431023052777,14448856384570),(14431023052777,14448856384570)⟩,⟨(180173419255686,180294890449607),(180419530882247,180541225448181)⟩⟩
private theorem minor310Cell22Weight9Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (759038017/10000000000 : ℝ)≤minorWeight p (80249/75000 : ℝ) (95449/75000 : ℝ) (95449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (80249/75000:ℚ))
    (RatInterval.point_contains (95449/75000:ℚ)) (RatInterval.point_contains (95449/75000:ℚ))
  have h0 : (((759038017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight9Corner1.range
    (RatInterval.point (80249/75000:ℚ)) (RatInterval.point (95449/75000:ℚ))
    (RatInterval.point (95449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight9Corner2 : MinorBoxPowers := ⟨⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(12406755693234,12410113226345),(12406755693234,12410113226345)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(14431023052777,14448856384570),(14431023052777,14448856384570)⟩,⟨(180173419255686,180294890449607),(180419530882247,180541225448181)⟩⟩
private theorem minor310Cell22Weight9Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (759038017/10000000000 : ℝ)≤minorWeight p (95449/75000 : ℝ) (80249/75000 : ℝ) (95449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (95449/75000:ℚ))
    (RatInterval.point_contains (80249/75000:ℚ)) (RatInterval.point_contains (95449/75000:ℚ))
  have h0 : (((759038017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight9Corner2.range
    (RatInterval.point (95449/75000:ℚ)) (RatInterval.point (80249/75000:ℚ))
    (RatInterval.point (95449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight9Corner3 : MinorBoxPowers := ⟨⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(21568297260792,21589108101845),(21568297260792,21589108101845)⟩,⟨(17733368693918,17767606385994),(17733368693918,17767606385994)⟩,⟨(233078646715122,233249783567821),(233458014953617,233629518922345)⟩⟩
private theorem minor310Cell22Weight9Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (759038017/10000000000 : ℝ)≤minorWeight p (95449/75000 : ℝ) (95449/75000 : ℝ) (95449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (95449/75000:ℚ))
    (RatInterval.point_contains (95449/75000:ℚ)) (RatInterval.point_contains (95449/75000:ℚ))
  have h0 : (((759038017/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight9Corner3.range
    (RatInterval.point (95449/75000:ℚ)) (RatInterval.point (95449/75000:ℚ))
    (RatInterval.point (95449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight9 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(80249/75000:ℚ), (95449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(80249/75000:ℚ), (95449/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(80249/75000:ℚ), (95449/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (759038017/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(80249/75000:ℚ), (95449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight9Corner0Sound p hp) (minor310Cell22Weight9Corner1Sound p hp) (minor310Cell22Weight9Corner2Sound p hp) (minor310Cell22Weight9Corner3Sound p hp)


private def minor310Cell22Weight10Corner0 : MinorBoxPowers := ⟨⟨(4354137014587,4358676076783),(4354137014587,4358676076783)⟩,⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(6939336260395,6947849825855),(6939336260395,6947849825855)⟩,⟨(45297551493586,45313505069394),(45322987592850,45338956059975)⟩⟩
private theorem minor310Cell22Weight10Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1413283253/10000000000 : ℝ)≤minorWeight p (19267/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (19267/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1413283253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight10Corner0.range
    (RatInterval.point (19267/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight10Corner1 : MinorBoxPowers := ⟨⟨(4354137014587,4358676076783),(4354137014587,4358676076783)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(7725747890045,7732440207688),(7725747890045,7732440207688)⟩,⟨(54614697058270,54636314228799),(54643612178657,54665247538646)⟩⟩
private theorem minor310Cell22Weight10Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1413283253/10000000000 : ℝ)≤minorWeight p (19267/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (19267/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1413283253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight10Corner1.range
    (RatInterval.point (19267/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight10Corner2 : MinorBoxPowers := ⟨⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(8201667877275,8207125936359),(8201667877275,8207125936359)⟩,⟨(53223765912772,53244512351303),(53246726472383,53267487216153)⟩⟩
private theorem minor310Cell22Weight10Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1413283253/10000000000 : ℝ)≤minorWeight p (22167/25000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (22167/25000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1413283253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight10Corner2.range
    (RatInterval.point (22167/25000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight10Corner3 : MinorBoxPowers := ⟨⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(9131135301707,9133920877752),(9131135301707,9133920877752)⟩,⟨(63138547660834,63165674005891),(63164717630747,63191861323305)⟩⟩
private theorem minor310Cell22Weight10Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1413283253/10000000000 : ℝ)≤minorWeight p (22167/25000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (22167/25000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1413283253/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight10Corner3.range
    (RatInterval.point (22167/25000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight10 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19267/25000:ℚ), (22167/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1413283253/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight10Corner0Sound p hp) (minor310Cell22Weight10Corner1Sound p hp) (minor310Cell22Weight10Corner2Sound p hp) (minor310Cell22Weight10Corner3Sound p hp)


private def minor310Cell22Weight11Corner0 : MinorBoxPowers := ⟨⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(8960413214440,8963714404125),(8960413214440,8963714404125)⟩,⟨(44009373870864,44024577693071),(44029281295182,44044496637789)⟩⟩
private theorem minor310Cell22Weight11Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (439237253/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (22167/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22167/25000:ℚ))
  have h0 : (((439237253/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22167/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight11Corner1 : MinorBoxPowers := ⟨⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(9975866694987,9975947581764),(9975866694987,9975947581764)⟩,⟨(53223765912772,53244512351303),(53246726472383,53267487216153)⟩⟩
private theorem minor310Cell22Weight11Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (439237253/2500000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (22167/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22167/25000:ℚ))
  have h0 : (((439237253/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22167/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight11Corner2 : MinorBoxPowers := ⟨⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(8633179326918,8634769495664),(8633179326918,8634769495664)⟩,⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(9975866694987,9975947581764),(9975866694987,9975947581764)⟩,⟨(53223765912772,53244512351303),(53246726472383,53267487216153)⟩⟩
private theorem minor310Cell22Weight11Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (439237253/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (22167/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (22167/25000:ℚ))
  have h0 : (((439237253/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (22167/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight11Corner3 : MinorBoxPowers := ⟨⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(11506486544505,11508512641667),(11506486544505,11508512641667)⟩,⟨(6811958367643,6815236283738),(6811958367643,6815236283738)⟩,⟨(11102487837885,11106398101798),(11102487837885,11106398101798)⟩,⟨(63138547660834,63165674005891),(63164717630747,63191861323305)⟩⟩
private theorem minor310Cell22Weight11Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (439237253/2500000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (22167/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (22167/25000:ℚ))
  have h0 : (((439237253/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (22167/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight11 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19267/25000:ℚ), (22167/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (439237253/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(19267/25000:ℚ), (22167/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight11Corner0Sound p hp) (minor310Cell22Weight11Corner1Sound p hp) (minor310Cell22Weight11Corner2Sound p hp) (minor310Cell22Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell22Weight12First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (3429/12500 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (3429/12500 : ℝ)
  have h2 : (⟨(3429/12500:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3429/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1904920087/10000000000000:ℚ), (20233677989/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (427/6250:ℚ) (1904920087,1925478043)) (right:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39346343502413/5000000000000:ℚ), (3944832000991/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) (right:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78694591924913/10000000000000:ℚ), (19764627360933/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23372293801699/2500000000000:ℚ), (94237743256929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(161034100207/10000000000000:ℚ), (20233677989/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) (right:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(337205405833/5000000000000:ℚ), (8481957813/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23202654645439/2500000000000:ℚ), (93563332445263/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23202654645439/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight12Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((3429/12500 : ℝ)^p+(191/100 : ℝ)^p) (3429/12500 : ℝ) := by
  let v0 : ℝ := (3429/12500 : ℝ)
  have h0 : (⟨(3429/12500:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3429/12500:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(161034100207/10000000000000:ℚ), (20233677989/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) (right:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39346343502413/5000000000000:ℚ), (3944832000991/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) (right:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78853721105033/10000000000000:ℚ), (19764627360933/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(93678220672779/10000000000000:ℚ), (94237743256929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(337205405833/5000000000000:ℚ), (8481957813/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(92999664047739/10000000000000:ℚ), (93563332445263/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (92999664047739/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight12Data : MinorBoxPowers := ⟨⟨(161034100207,161869423912),(161034100207,161869423912)⟩,⟨(161034100207,161869423912),(161034100207,161869423912)⟩,⟨(78692687004826,78896640019820),(78692687004826,78896640019820)⟩,⟨(457937083094,462700270856),(457937083094,462700270856)⟩,⟨(326457480156555,326722838499831),(327891383971853,328158243097335)⟩⟩

private theorem minor310Cell22Weight12 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(14173371/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight12First p hp y hy)
  have boundY : minorWeight p (3429/12500 : ℝ) y (191/100 : ℝ)≤minorWeight p (3429/12500 : ℝ) (3429/12500 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (3429/12500 : ℝ) y,minorWeight_swap p (3429/12500 : ℝ) (3429/12500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(3429/12500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (3429/12500:ℚ)) (RatInterval.point_contains (3429/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell22Weight12Data.range (RatInterval.point (3429/12500:ℚ)) (RatInterval.point (3429/12500:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((14173371/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight13First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(427/6250 : ℝ)^p) (3429/12500 : ℝ) := by
  let v0 : ℝ := (427/6250 : ℝ)
  have h0 : (⟨(427/6250:ℚ), (427/6250:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (427/6250:ℚ)
  let v2 : ℝ := (3429/12500 : ℝ)
  have h2 : (⟨(3429/12500:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3429/12500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39346343502413/5000000000000:ℚ), (105173649784129/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) (right:=powerIntervalFromScaled (209/100:ℚ) (104863985613857,105173649784129)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1904920087/10000000000000:ℚ), (1925478043/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (427/6250:ℚ) (1904920087,1925478043)) (right:=powerIntervalFromScaled (427/6250:ℚ) (1904920087,1925478043)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78694591924913/10000000000000:ℚ), (26293893815543/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23372293801699/2500000000000:ℚ), (12536928571251/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(161034100207/10000000000000:ℚ), (20233677989/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) (right:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(337205405833/5000000000000:ℚ), (8481957813/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23202654645439/2500000000000:ℚ), (31173718725211/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23202654645439/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight13Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((3429/12500 : ℝ)^p+(427/6250 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (3429/12500 : ℝ)
  have h0 : (⟨(3429/12500:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3429/12500:ℚ)
  let v2 : ℝ := (427/6250 : ℝ)
  have h2 : (⟨(427/6250:ℚ), (427/6250:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (427/6250:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(161034100207/10000000000000:ℚ), (20233677989/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) (right:=powerIntervalFromScaled (3429/12500:ℚ) (161034100207,161869423912)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1904920087/10000000000000:ℚ), (1925478043/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (427/6250:ℚ) (1904920087,1925478043)) (right:=powerIntervalFromScaled (427/6250:ℚ) (1904920087,1925478043)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(81469510147/5000000000000:ℚ), (32758980391/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(193571556109/10000000000000:ℚ), (195243523131/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39346343502413/5000000000000:ℚ), (3944832000991/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) (right:=powerIntervalFromScaled (191/100:ℚ) (78692687004826,78896640019820)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(329564973176211/10000000000000:ℚ), (165367357481543/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-330541143406977/10000000000000:ℚ), (-8234243241327/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-8234243241327/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight13Data : MinorBoxPowers := ⟨⟨(161034100207,161869423912),(161034100207,161869423912)⟩,⟨(78692687004826,78896640019820),(78692687004826,78896640019820)⟩,⟨(1904920087,1925478043),(1904920087,1925478043)⟩,⟨(4628014175446,4639995049024),(4628014175446,4639995049024)⟩,⟨(325349558912695,325613758666530),(326775803815052,327041495202164)⟩⟩

private theorem minor310Cell22Weight13 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(427/6250 : ℝ)^p) : minorWeight p x y z≤(71307843/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(427/6250:ℚ), (3429/12500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(427/6250 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight13First p hp y hy)
  have boundY : minorWeight p (3429/12500 : ℝ) y (427/6250 : ℝ)≤minorWeight p (3429/12500 : ℝ) (191/100 : ℝ) (427/6250 : ℝ) := by
    rw [minorWeight_swap p (3429/12500 : ℝ) y,minorWeight_swap p (3429/12500 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(3429/12500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (3429/12500:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (427/6250:ℚ))
  have exactUpper : ((minor310Cell22Weight13Data.range (RatInterval.point (3429/12500:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (427/6250:ℚ))).hi:ℝ)≤
      (((71307843/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight14Corner0 : MinorBoxPowers := ⟨⟨(10762583685373,10763576137932),(10762583685373,10763576137932)⟩,⟨(10762583685373,10763576137932),(10762583685373,10763576137932)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(10562998888567,10564947074787),(10562998888567,10564947074787)⟩,⟨(129751207498403,129828748841222),(129889150322901,129966806292962)⟩⟩
private theorem minor310Cell22Weight14Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1064237/15625000 : ℝ)≤minorWeight p (25583/25000 : ℝ) (25583/25000 : ℝ) (32983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (25583/25000:ℚ))
    (RatInterval.point_contains (25583/25000:ℚ)) (RatInterval.point_contains (32983/25000:ℚ))
  have h0 : (((1064237/15625000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight14Corner0.range
    (RatInterval.point (25583/25000:ℚ)) (RatInterval.point (25583/25000:ℚ))
    (RatInterval.point (32983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight14Corner1 : MinorBoxPowers := ⟨⟨(10762583685373,10763576137932),(10762583685373,10763576137932)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(14284649564868,14301811084035),(14284649564868,14301811084035)⟩,⟨(200322391241776,200462400096305),(200634641436507,200774941420607)⟩⟩
private theorem minor310Cell22Weight14Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1064237/15625000 : ℝ)≤minorWeight p (25583/25000 : ℝ) (32983/25000 : ℝ) (32983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (25583/25000:ℚ))
    (RatInterval.point_contains (32983/25000:ℚ)) (RatInterval.point_contains (32983/25000:ℚ))
  have h0 : (((1064237/15625000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight14Corner1.range
    (RatInterval.point (25583/25000:ℚ)) (RatInterval.point (32983/25000:ℚ))
    (RatInterval.point (32983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight14Corner2 : MinorBoxPowers := ⟨⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(10762583685373,10763576137932),(10762583685373,10763576137932)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(14284649564868,14301811084035),(14284649564868,14301811084035)⟩,⟨(200322391241776,200462400096305),(200634641436507,200774941420607)⟩⟩
private theorem minor310Cell22Weight14Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1064237/15625000 : ℝ)≤minorWeight p (32983/25000 : ℝ) (25583/25000 : ℝ) (32983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (32983/25000:ℚ))
    (RatInterval.point_contains (25583/25000:ℚ)) (RatInterval.point_contains (32983/25000:ℚ))
  have h0 : (((1064237/15625000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight14Corner2.range
    (RatInterval.point (32983/25000:ℚ)) (RatInterval.point (25583/25000:ℚ))
    (RatInterval.point (32983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight14Corner3 : MinorBoxPowers := ⟨⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(24192250221063,24219081371248),(24192250221063,24219081371248)⟩,⟨(19317545646241,19360418829883),(19317545646241,19360418829883)⟩,⟨(282867642983826,283088112198413),(283396882766892,283617888051172)⟩⟩
private theorem minor310Cell22Weight14Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1064237/15625000 : ℝ)≤minorWeight p (32983/25000 : ℝ) (32983/25000 : ℝ) (32983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (32983/25000:ℚ))
    (RatInterval.point_contains (32983/25000:ℚ)) (RatInterval.point_contains (32983/25000:ℚ))
  have h0 : (((1064237/15625000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight14Corner3.range
    (RatInterval.point (32983/25000:ℚ)) (RatInterval.point (32983/25000:ℚ))
    (RatInterval.point (32983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight14 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(25583/25000:ℚ), (32983/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(25583/25000:ℚ), (32983/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(25583/25000:ℚ), (32983/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1064237/15625000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(25583/25000:ℚ), (32983/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight14Corner0Sound p hp) (minor310Cell22Weight14Corner1Sound p hp) (minor310Cell22Weight14Corner2Sound p hp) (minor310Cell22Weight14Corner3Sound p hp)


private def minor310Cell22Weight15Corner0 : MinorBoxPowers := ⟨⟨(4060634029361,4065222622569),(4060634029361,4065222622569)⟩,⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(6634438919036,6643580053743),(6634438919036,6643580053743)⟩,⟨(44724988492243,44740607751647),(44754240058497,44769876356476)⟩⟩
private theorem minor310Cell22Weight15Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (13358747/100000000 : ℝ)≤minorWeight p (56551/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (56551/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13358747/100000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight15Corner0.range
    (RatInterval.point (56551/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight15Corner1 : MinorBoxPowers := ⟨⟨(4060634029361,4065222622569),(4060634029361,4065222622569)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(7655972943367,7662838108511),(7655972943367,7662838108511)⟩,⟨(57252244965485,57275535781012),(57287248481770,57310561702147)⟩⟩
private theorem minor310Cell22Weight15Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (13358747/100000000 : ℝ)≤minorWeight p (56551/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (56551/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13358747/100000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight15Corner1.range
    (RatInterval.point (56551/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight15Corner2 : MinorBoxPowers := ⟨⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(8228996953648,8234381278177),(8228996953648,8234381278177)⟩,⟨(54989235687503,55011088742524),(55015487980716,55037357591798)⟩⟩
private theorem minor310Cell22Weight15Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (13358747/100000000 : ℝ)≤minorWeight p (67751/75000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (67751/75000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13358747/100000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight15Corner2.range
    (RatInterval.point (67751/75000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight15Corner3 : MinorBoxPowers := ⟨⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(9496052160103,9497700057497),(9496052160103,9497700057497)⟩,⟨(68537039069405,68567796056810),(68568614656458,68599393179058)⟩⟩
private theorem minor310Cell22Weight15Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (13358747/100000000 : ℝ)≤minorWeight p (67751/75000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (67751/75000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((13358747/100000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight15Corner3.range
    (RatInterval.point (67751/75000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight15 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(56551/75000:ℚ), (67751/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (13358747/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight15Corner0Sound p hp) (minor310Cell22Weight15Corner1Sound p hp) (minor310Cell22Weight15Corner2Sound p hp) (minor310Cell22Weight15Corner3Sound p hp)


private def minor310Cell22Weight16Corner0 : MinorBoxPowers := ⟨⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(8628529792747,8632802000157),(8628529792747,8632802000157)⟩,⟨(42681011419108,42695451313199),(42702331550340,42716783630080)⟩⟩
private theorem minor310Cell22Weight16Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (104637289/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (67751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (67751/75000:ℚ))
  have h0 : (((104637289/625000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (67751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight16Corner1 : MinorBoxPowers := ⟨⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(9957102844789,9957246486818),(9957102844789,9957246486818)⟩,⟨(54989235687503,55011088742524),(55015487980716,55037357591798)⟩⟩
private theorem minor310Cell22Weight16Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (104637289/625000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (67751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (67751/75000:ℚ))
  have h0 : (((104637289/625000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (67751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight16Corner2 : MinorBoxPowers := ⟨⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(8207749790299,8209781473041),(8207749790299,8209781473041)⟩,⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(9957102844789,9957246486818),(9957102844789,9957246486818)⟩,⟨(54989235687503,55011088742524),(55015487980716,55037357591798)⟩⟩
private theorem minor310Cell22Weight16Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (104637289/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (67751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (67751/75000:ℚ))
  have h0 : (((104637289/625000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (67751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight16Corner3 : MinorBoxPowers := ⟨⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(12041347739265,12044154611102),(12041347739265,12044154611102)⟩,⟨(7229152606990,7232092546096),(7229152606990,7232092546096)⟩,⟨(11484887247202,11490242189934),(11484887247202,11490242189934)⟩,⟨(68537039069405,68567796056810),(68568614656458,68599393179058)⟩⟩
private theorem minor310Cell22Weight16Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (104637289/625000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (67751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (67751/75000:ℚ))
  have h0 : (((104637289/625000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (67751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight16 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(56551/75000:ℚ), (67751/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (104637289/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(56551/75000:ℚ), (67751/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight16Corner0Sound p hp) (minor310Cell22Weight16Corner1Sound p hp) (minor310Cell22Weight16Corner2Sound p hp) (minor310Cell22Weight16Corner3Sound p hp)


private theorem minor310Cell22Weight17First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (22949/75000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (22949/75000 : ℝ)
  have h2 : (⟨(22949/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22949/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(130502917/5000000000000:ℚ), (7165881133/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2749/75000:ℚ) (261005834,264480566)) (right:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9352446584713/1250000000000:ℚ), (37504368672087/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) (right:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37409916841769/5000000000000:ℚ), (7523804554043/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88885962416043/10000000000000:ℚ), (89683750284193/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(14264035319/625000000000:ℚ), (7165881133/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) (right:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(191160895731/2000000000000:ℚ), (480629979353/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87924702457337/10000000000000:ℚ), (44363972902769/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87924702457337/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight17Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22949/75000 : ℝ)^p+(47/25 : ℝ)^p) (22949/75000 : ℝ) := by
  let v0 : ℝ := (22949/75000 : ℝ)
  have h0 : (⟨(22949/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22949/75000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(14264035319/625000000000:ℚ), (7165881133/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) (right:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9352446584713/1250000000000:ℚ), (37504368672087/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) (right:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9380974655351/1250000000000:ℚ), (7523804554043/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17831356624891/2000000000000:ℚ), (89683750284193/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(191160895731/2000000000000:ℚ), (480629979353/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(88195523165749/10000000000000:ℚ), (44363972902769/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (88195523165749/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight17Data : MinorBoxPowers := ⟨⟨(228224565104,229308196256),(228224565104,229308196256)⟩,⟨(228224565104,229308196256),(228224565104,229308196256)⟩,⟨(74819572677704,75008737344174),(74819572677704,75008737344174)⟩,⟨(594175535298,599831330396),(594175535298,599831330396)⟩,⟨(300833996841683,301072790749753),(302124553837000,302364673863945)⟩⟩

private theorem minor310Cell22Weight17 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(4984737/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight17First p hp y hy)
  have boundY : minorWeight p (22949/75000 : ℝ) y (47/25 : ℝ)≤minorWeight p (22949/75000 : ℝ) (22949/75000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (22949/75000 : ℝ) y,minorWeight_swap p (22949/75000 : ℝ) (22949/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22949/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (22949/75000:ℚ)) (RatInterval.point_contains (22949/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell22Weight17Data.range (RatInterval.point (22949/75000:ℚ)) (RatInterval.point (22949/75000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((4984737/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight18First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2749/75000 : ℝ)^p) (22949/75000 : ℝ) := by
  let v0 : ℝ := (2749/75000 : ℝ)
  have h0 : (⟨(2749/75000:ℚ), (2749/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2749/75000:ℚ)
  let v2 : ℝ := (22949/75000 : ℝ)
  have h2 : (⟨(22949/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22949/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9352446584713/1250000000000:ℚ), (27517189632909/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) (right:=powerIntervalFromScaled (53/25:ℚ) (109738425471383,110068758531636)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(130502917/5000000000000:ℚ), (132240283/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2749/75000:ℚ) (261005834,264480566)) (right:=powerIntervalFromScaled (2749/75000:ℚ) (261005834,264480566)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37409916841769/5000000000000:ℚ), (55034511506101/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88885962416043/10000000000000:ℚ), (26240455086109/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(14264035319/625000000000:ℚ), (7165881133/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) (right:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(191160895731/2000000000000:ℚ), (480629979353/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(87924702457337/10000000000000:ℚ), (13024647095189/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (87924702457337/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight18Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22949/75000 : ℝ)^p+(2749/75000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (22949/75000 : ℝ)
  have h0 : (⟨(22949/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22949/75000:ℚ)
  let v2 : ℝ := (2749/75000 : ℝ)
  have h2 : (⟨(2749/75000:ℚ), (2749/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2749/75000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14264035319/625000000000:ℚ), (7165881133/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) (right:=powerIntervalFromScaled (22949/75000:ℚ) (228224565104,229308196256)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(130502917/5000000000000:ℚ), (132240283/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2749/75000:ℚ) (261005834,264480566)) (right:=powerIntervalFromScaled (2749/75000:ℚ) (261005834,264480566)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(114242785469/5000000000000:ℚ), (114786338411/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(135720429137/5000000000000:ℚ), (68412657693/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9352446584713/1250000000000:ℚ), (37504368672087/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) (right:=powerIntervalFromScaled (47/25:ℚ) (74819572677704,75008737344174)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(19584023148389/625000000000:ℚ), (157218313473389/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-39270648261063/1250000000000:ℚ), (-78267679935863/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-78267679935863/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight18Data : MinorBoxPowers := ⟨⟨(228224565104,229308196256),(228224565104,229308196256)⟩,⟨(74819572677704,75008737344174),(74819572677704,75008737344174)⟩,⟨(261005834,264480566),(261005834,264480566)⟩,⟨(5173131751878,5184586181214),(5173131751878,5184586181214)⟩,⟨(299299291781382,299536510376916),(300579891590576,300818424543456)⟩⟩

private theorem minor310Cell22Weight18 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2749/75000 : ℝ)^p) : minorWeight p x y z≤(86612069/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2749/75000:ℚ), (22949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2749/75000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight18First p hp y hy)
  have boundY : minorWeight p (22949/75000 : ℝ) y (2749/75000 : ℝ)≤minorWeight p (22949/75000 : ℝ) (47/25 : ℝ) (2749/75000 : ℝ) := by
    rw [minorWeight_swap p (22949/75000 : ℝ) y,minorWeight_swap p (22949/75000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(22949/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (22949/75000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (2749/75000:ℚ))
  have exactUpper : ((minor310Cell22Weight18Data.range (RatInterval.point (22949/75000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (2749/75000:ℚ))).hi:ℝ)≤
      (((86612069/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight19Corner0 : MinorBoxPowers := ⟨⟨(9273666501969,9274542849872),(9273666501969,9274542849872)⟩,⟨(9273666501969,9274542849872),(9273666501969,9274542849872)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(9452380617853,9454167174509),(9452380617853,9454167174509)⟩,⟨(129068770358753,129145745116381),(129238308504040,129315423940252)⟩⟩
private theorem minor310Cell22Weight19Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (76686449/1250000000 : ℝ)≤minorWeight p (73249/75000 : ℝ) (73249/75000 : ℝ) (102449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73249/75000:ℚ))
    (RatInterval.point_contains (73249/75000:ℚ)) (RatInterval.point_contains (102449/75000:ℚ))
  have h0 : (((76686449/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight19Corner0.range
    (RatInterval.point (73249/75000:ℚ)) (RatInterval.point (73249/75000:ℚ))
    (RatInterval.point (102449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight19Corner1 : MinorBoxPowers := ⟨⟨(9273666501969,9274542849872),(9273666501969,9274542849872)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(14083870837194,14100119101906),(14083870837194,14100119101906)⟩,⟨(224778092815379,224941233669521),(225187362221809,225350895673916)⟩⟩
private theorem minor310Cell22Weight19Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (76686449/1250000000 : ℝ)≤minorWeight p (73249/75000 : ℝ) (102449/75000 : ℝ) (102449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73249/75000:ℚ))
    (RatInterval.point_contains (102449/75000:ℚ)) (RatInterval.point_contains (102449/75000:ℚ))
  have h0 : (((76686449/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight19Corner1.range
    (RatInterval.point (73249/75000:ℚ)) (RatInterval.point (102449/75000:ℚ))
    (RatInterval.point (102449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight19Corner2 : MinorBoxPowers := ⟨⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(9273666501969,9274542849872),(9273666501969,9274542849872)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(14083870837194,14100119101906),(14083870837194,14100119101906)⟩,⟨(224778092815379,224941233669521),(225187362221809,225350895673916)⟩⟩
private theorem minor310Cell22Weight19Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (76686449/1250000000 : ℝ)≤minorWeight p (102449/75000 : ℝ) (73249/75000 : ℝ) (102449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (102449/75000:ℚ))
    (RatInterval.point_contains (73249/75000:ℚ)) (RatInterval.point_contains (102449/75000:ℚ))
  have h0 : (((76686449/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight19Corner2.range
    (RatInterval.point (102449/75000:ℚ)) (RatInterval.point (73249/75000:ℚ))
    (RatInterval.point (102449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight19Corner3 : MinorBoxPowers := ⟨⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(27027340634998,27061078498439),(27027340634998,27061078498439)⟩,⟨(20980739402795,21033152041336),(20980739402795,21033152041336)⟩,⟨(340989539577736,341270174708174),(341707635129919,341989028954994)⟩⟩
private theorem minor310Cell22Weight19Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (76686449/1250000000 : ℝ)≤minorWeight p (102449/75000 : ℝ) (102449/75000 : ℝ) (102449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (102449/75000:ℚ))
    (RatInterval.point_contains (102449/75000:ℚ)) (RatInterval.point_contains (102449/75000:ℚ))
  have h0 : (((76686449/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight19Corner3.range
    (RatInterval.point (102449/75000:ℚ)) (RatInterval.point (102449/75000:ℚ))
    (RatInterval.point (102449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight19 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73249/75000:ℚ), (102449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73249/75000:ℚ), (102449/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73249/75000:ℚ), (102449/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (76686449/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73249/75000:ℚ), (102449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight19Corner0Sound p hp) (minor310Cell22Weight19Corner1Sound p hp) (minor310Cell22Weight19Corner2Sound p hp) (minor310Cell22Weight19Corner3Sound p hp)


private def minor310Cell22Weight20Corner0 : MinorBoxPowers := ⟨⟨(3781012684128,3785623748249),(3781012684128,3785623748249)⟩,⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(6337320000026,6347027549094),(6337320000026,6347027549094)⟩,⟨(44295371794067,44310741324091),(44328401195941,44343789891066)⟩⟩
private theorem minor310Cell22Weight20Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (314949257/2500000000 : ℝ)≤minorWeight p (55301/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (55301/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((314949257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight20Corner0.range
    (RatInterval.point (55301/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight20Corner1 : MinorBoxPowers := ⟨⟨(3781012684128,3785623748249),(3781012684128,3785623748249)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(7580599999936,7587649487685),(7580599999936,7587649487685)⟩,⟨(60106386098948,60131519898006),(60148024346085,60173185269592)⟩⟩
private theorem minor310Cell22Weight20Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (314949257/2500000000 : ℝ)≤minorWeight p (55301/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (55301/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((314949257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight20Corner1.range
    (RatInterval.point (55301/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight20Corner2 : MinorBoxPowers := ⟨⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(8250562113076,8255888039789),(8250562113076,8255888039789)⟩,⟨(56944549387611,56967643470258),(56974097285701,56997210243739)⟩⟩
private theorem minor310Cell22Weight20Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (314949257/2500000000 : ℝ)≤minorWeight p (69001/75000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (69001/75000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((314949257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight20Corner2.range
    (RatInterval.point (69001/75000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight20Corner3 : MinorBoxPowers := ⟨⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(9869189366104,9869625453955),(9869189366104,9869625453955)⟩,⟨(74308315469872,74343063427782),(74345866070178,74380640346712)⟩⟩
private theorem minor310Cell22Weight20Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (314949257/2500000000 : ℝ)≤minorWeight p (69001/75000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (69001/75000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((314949257/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight20Corner3.range
    (RatInterval.point (69001/75000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight20 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(55301/75000:ℚ), (69001/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (314949257/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight20Corner0Sound p hp) (minor310Cell22Weight20Corner1Sound p hp) (minor310Cell22Weight20Corner2Sound p hp) (minor310Cell22Weight20Corner3Sound p hp)


private def minor310Cell22Weight21Corner0 : MinorBoxPowers := ⟨⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(8303895799625,8309076491173),(8303895799625,8309076491173)⟩,⟨(41509016117956,41522790007133),(41531349339295,41545135848229)⟩⟩
private theorem minor310Cell22Weight21Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (798245727/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (69001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69001/75000:ℚ))
  have h0 : (((798245727/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight21Corner1 : MinorBoxPowers := ⟨⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(9932986261992,9933210387653),(9932986261992,9933210387653)⟩,⟨(56944549387611,56967643470258),(56974097285701,56997210243739)⟩⟩
private theorem minor310Cell22Weight21Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (798245727/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (69001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69001/75000:ℚ))
  have h0 : (((798245727/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight21Corner2 : MinorBoxPowers := ⟨⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(7796943926478,7799375752708),(7796943926478,7799375752708)⟩,⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(9932986261992,9933210387653),(9932986261992,9933210387653)⟩,⟨(56944549387611,56967643470258),(56974097285701,56997210243739)⟩⟩
private theorem minor310Cell22Weight21Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (798245727/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (69001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (69001/75000:ℚ))
  have h0 : (((798245727/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (69001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight21Corner3 : MinorBoxPowers := ⟨⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(12593028436110,12596671907675),(12593028436110,12596671907675)⟩,⟨(7663564828410,7666120811761),(7663564828410,7666120811761)⟩,⟨(11874805667054,11881678005329),(11874805667054,11881678005329)⟩,⟨(74308315469872,74343063427782),(74345866070178,74380640346712)⟩⟩
private theorem minor310Cell22Weight21Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (798245727/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (69001/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (69001/75000:ℚ))
  have h0 : (((798245727/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (69001/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight21 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(55301/75000:ℚ), (69001/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (798245727/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(55301/75000:ℚ), (69001/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight21Corner0Sound p hp) (minor310Cell22Weight21Corner1Sound p hp) (minor310Cell22Weight21Corner2Sound p hp) (minor310Cell22Weight21Corner3Sound p hp)


private theorem minor310Cell22Weight22First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (6331/18750 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (6331/18750 : ℝ)
  have h2 : (⟨(6331/18750:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6331/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(89627/2000000000000:ℚ), (313881471661/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (187/37500:ℚ) (448135,457742)) (right:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(71079353681543/10000000000000:ℚ), (8906809631303/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) (right:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35539677064839/5000000000000:ℚ), (14313671704417/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84442272706057/10000000000000:ℚ), (42654741679163/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(312521258369/10000000000000:ℚ), (313881471661/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) (right:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1308839030049/10000000000000:ℚ), (1315791129203/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41563240788427/5000000000000:ℚ), (84000644328277/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41563240788427/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight22Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((6331/18750 : ℝ)^p+(37/20 : ℝ)^p) (6331/18750 : ℝ) := by
  let v0 : ℝ := (6331/18750 : ℝ)
  have h0 : (⟨(6331/18750:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6331/18750:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(312521258369/10000000000000:ℚ), (313881471661/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) (right:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(71079353681543/10000000000000:ℚ), (8906809631303/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) (right:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8923984367489/1250000000000:ℚ), (14313671704417/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16962709485723/2000000000000:ℚ), (42654741679163/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1308839030049/10000000000000:ℚ), (1315791129203/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(20874439074853/2500000000000:ℚ), (84000644328277/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (20874439074853/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight22Data : MinorBoxPowers := ⟨⟨(312521258369,313881471661),(312521258369,313881471661)⟩,⟨(312521258369,313881471661),(312521258369,313881471661)⟩,⟨(71079353681543,71254477050424),(71079353681543,71254477050424)⟩,⟨(751406526386,757961583643),(751406526386,757961583643)⟩,⟨(277157823616071,277372524108750),(278318017067201,278533887518158)⟩⟩

private theorem minor310Cell22Weight22 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(27347653/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight22First p hp y hy)
  have boundY : minorWeight p (6331/18750 : ℝ) y (37/20 : ℝ)≤minorWeight p (6331/18750 : ℝ) (6331/18750 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (6331/18750 : ℝ) y,minorWeight_swap p (6331/18750 : ℝ) (6331/18750 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(6331/18750 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (6331/18750:ℚ)) (RatInterval.point_contains (6331/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell22Weight22Data.range (RatInterval.point (6331/18750:ℚ)) (RatInterval.point (6331/18750:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((27347653/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight23First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(187/37500 : ℝ)^p) (6331/18750 : ℝ) := by
  let v0 : ℝ := (187/37500 : ℝ)
  have h0 : (⟨(187/37500:ℚ), (187/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (187/37500:ℚ)
  let v2 : ℝ := (6331/18750 : ℝ)
  have h2 : (⟨(6331/18750:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6331/18750:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(71079353681543/10000000000000:ℚ), (11511808701211/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) (right:=powerIntervalFromScaled (43/20:ℚ) (114766149306427,115118087012110)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(89627/2000000000000:ℚ), (228871/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (187/37500:ℚ) (448135,457742)) (right:=powerIntervalFromScaled (187/37500:ℚ) (448135,457742)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35539677064839/5000000000000:ℚ), (28779521867463/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(84442272706057/10000000000000:ℚ), (1072037189563/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(312521258369/10000000000000:ℚ), (313881471661/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) (right:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1308839030049/10000000000000:ℚ), (1315791129203/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(41563240788427/5000000000000:ℚ), (27182384246803/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (41563240788427/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight23Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((6331/18750 : ℝ)^p+(187/37500 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (6331/18750 : ℝ)
  have h0 : (⟨(6331/18750:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6331/18750:ℚ)
  let v2 : ℝ := (187/37500 : ℝ)
  have h2 : (⟨(187/37500:ℚ), (187/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (187/37500:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(312521258369/10000000000000:ℚ), (313881471661/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) (right:=powerIntervalFromScaled (6331/18750:ℚ) (312521258369,313881471661)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(89627/2000000000000:ℚ), (228871/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (187/37500:ℚ) (448135,457742)) (right:=powerIntervalFromScaled (187/37500:ℚ) (448135,457742)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(39065213313/1250000000000:ℚ), (313881929403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(185637893663/5000000000000:ℚ), (374147259849/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(71079353681543/10000000000000:ℚ), (8906809631303/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) (right:=powerIntervalFromScaled (37/20:ℚ) (71079353681543,71254477050424)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(148840166609151/5000000000000:ℚ), (149349383897689/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-74581873002013/2500000000000:ℚ), (-297306185958453/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-297306185958453/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight23Data : MinorBoxPowers := ⟨⟨(312521258369,313881471661),(312521258369,313881471661)⟩,⟨(71079353681543,71254477050424),(71079353681543,71254477050424)⟩,⟨(448135,457742),(448135,457742)⟩,⟨(5706977780502,5717729567400),(5706977780502,5717729567400)⟩,⟨(275123823800334,275336475911659),(276271694194283,276485501862429)⟩⟩

private theorem minor310Cell22Weight23 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(187/37500 : ℝ)^p) : minorWeight p x y z≤(207823863/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(187/37500:ℚ), (6331/18750:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(187/37500 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight23First p hp y hy)
  have boundY : minorWeight p (6331/18750 : ℝ) y (187/37500 : ℝ)≤minorWeight p (6331/18750 : ℝ) (37/20 : ℝ) (187/37500 : ℝ) := by
    rw [minorWeight_swap p (6331/18750 : ℝ) y,minorWeight_swap p (6331/18750 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(6331/18750 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (6331/18750:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (187/37500:ℚ))
  have exactUpper : ((minor310Cell22Weight23Data.range (RatInterval.point (6331/18750:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (187/37500:ℚ))).hi:ℝ)≤
      (((207823863/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell22Weight24Corner0 : MinorBoxPowers := ⟨⟨(7931908521078,7934211806700),(7931908521078,7934211806700)⟩,⟨(7931908521078,7934211806700),(7931908521078,7934211806700)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(8411016896360,8415902425992),(8411016896360,8415902425992)⟩,⟨(130848451018379,130926905088027),(131070425944495,131149064922545)⟩⟩
private theorem minor310Cell22Weight24Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (271390189/5000000000 : ℝ)≤minorWeight p (69749/75000 : ℝ) (69749/75000 : ℝ) (105949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (69749/75000:ℚ))
    (RatInterval.point_contains (69749/75000:ℚ)) (RatInterval.point_contains (105949/75000:ℚ))
  have h0 : (((271390189/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight24Corner0.range
    (RatInterval.point (69749/75000:ℚ)) (RatInterval.point (69749/75000:ℚ))
    (RatInterval.point (105949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight24Corner1 : MinorBoxPowers := ⟨⟨(7931908521078,7934211806700),(7931908521078,7934211806700)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(13829059236839,13844162433088),(13829059236839,13844162433088)⟩,⟨(254051541058408,254243183318985),(254589682149565,254781856020583)⟩⟩
private theorem minor310Cell22Weight24Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (271390189/5000000000 : ℝ)≤minorWeight p (69749/75000 : ℝ) (105949/75000 : ℝ) (105949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (69749/75000:ℚ))
    (RatInterval.point_contains (105949/75000:ℚ)) (RatInterval.point_contains (105949/75000:ℚ))
  have h0 : (((271390189/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight24Corner1.range
    (RatInterval.point (69749/75000:ℚ)) (RatInterval.point (105949/75000:ℚ))
    (RatInterval.point (105949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight24Corner2 : MinorBoxPowers := ⟨⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(7931908521078,7934211806700),(7931908521078,7934211806700)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(13829059236839,13844162433088),(13829059236839,13844162433088)⟩,⟨(254051541058408,254243183318985),(254589682149565,254781856020583)⟩⟩
private theorem minor310Cell22Weight24Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (271390189/5000000000 : ℝ)≤minorWeight p (105949/75000 : ℝ) (69749/75000 : ℝ) (105949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (105949/75000:ℚ))
    (RatInterval.point_contains (69749/75000:ℚ)) (RatInterval.point_contains (105949/75000:ℚ))
  have h0 : (((271390189/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight24Corner2.range
    (RatInterval.point (105949/75000:ℚ)) (RatInterval.point (69749/75000:ℚ))
    (RatInterval.point (105949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight24Corner3 : MinorBoxPowers := ⟨⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(30082469724155,30124068791076),(30082469724155,30124068791076)⟩,⟨(22723989620581,22786880092535),(22723989620581,22786880092535)⟩,⟨(408481379599255,408834770670411),(409434371747224,409788809875750)⟩⟩
private theorem minor310Cell22Weight24Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (271390189/5000000000 : ℝ)≤minorWeight p (105949/75000 : ℝ) (105949/75000 : ℝ) (105949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (105949/75000:ℚ))
    (RatInterval.point_contains (105949/75000:ℚ)) (RatInterval.point_contains (105949/75000:ℚ))
  have h0 : (((271390189/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight24Corner3.range
    (RatInterval.point (105949/75000:ℚ)) (RatInterval.point (105949/75000:ℚ))
    (RatInterval.point (105949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight24 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(69749/75000:ℚ), (105949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(69749/75000:ℚ), (105949/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(69749/75000:ℚ), (105949/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (271390189/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(69749/75000:ℚ), (105949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight24Corner0Sound p hp) (minor310Cell22Weight24Corner1Sound p hp) (minor310Cell22Weight24Corner2Sound p hp) (minor310Cell22Weight24Corner3Sound p hp)


private def minor310Cell22Weight25Corner0 : MinorBoxPowers := ⟨⟨(3514908013394,3519516405823),(3514908013394,3519516405823)⟩,⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(6047924538675,6058138924344),(6047924538675,6058138924344)⟩,⟨(44005942711668,44021144548479),(44042744575794,44057967710774)⟩⟩
private theorem minor310Cell22Weight25Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (296367423/2500000000 : ℝ)≤minorWeight p (18017/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18017/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((296367423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight25Corner0.range
    (RatInterval.point (18017/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight25Corner1 : MinorBoxPowers := ⟨⟨(3514908013394,3519516405823),(3514908013394,3519516405823)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(7499657145601,7506901782620),(7499657145601,7506901782620)⟩,⟨(63187106218001,63214264753472),(63235979686902,63263170630339)⟩⟩
private theorem minor310Cell22Weight25Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (296367423/2500000000 : ℝ)≤minorWeight p (18017/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18017/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((296367423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight25Corner1.range
    (RatInterval.point (18017/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight25Corner2 : MinorBoxPowers := ⟨⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(8266356031570,8271639069121),(8266356031570,8271639069121)⟩,⟨(59097917444195,59122396361312),(59130774182936,59155274373755)⟩⟩
private theorem minor310Cell22Weight25Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (296367423/2500000000 : ℝ)≤minorWeight p (23417/25000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23417/25000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((296367423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight25Corner2.range
    (RatInterval.point (23417/25000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight25Corner3 : MinorBoxPowers := ⟨⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(10249745482668,10250596826039),(10249745482668,10250596826039)⟩,⟨(80472085507924,80511211239123),(80516219640651,80555377125362)⟩⟩
private theorem minor310Cell22Weight25Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (296367423/2500000000 : ℝ)≤minorWeight p (23417/25000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23417/25000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((296367423/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight25Corner3.range
    (RatInterval.point (23417/25000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight25 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18017/25000:ℚ), (23417/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (296367423/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight25Corner0Sound p hp) (minor310Cell22Weight25Corner1Sound p hp) (minor310Cell22Weight25Corner2Sound p hp) (minor310Cell22Weight25Corner3Sound p hp)


private def minor310Cell22Weight26Corner0 : MinorBoxPowers := ⟨⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(7986466591634,7992494538077),(7986466591634,7992494538077)⟩,⟨(40488151997246,40501352046420),(40511120469655,40524333364230)⟩⟩
private theorem minor310Cell22Weight26Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (761729593/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (23417/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23417/25000:ℚ))
  have h0 : (((761729593/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23417/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight26Corner1 : MinorBoxPowers := ⟨⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(9903523243228,9903845429226),(9903523243228,9903845429226)⟩,⟨(59097917444195,59122396361312),(59130774182936,59155274373755)⟩⟩
private theorem minor310Cell22Weight26Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (761729593/5000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (23417/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23417/25000:ℚ))
  have h0 : (((761729593/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23417/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight26Corner2 : MinorBoxPowers := ⟨⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(7400484004773,7403276310131),(7400484004773,7403276310131)⟩,⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(9903523243228,9903845429226),(9903523243228,9903845429226)⟩,⟨(59097917444195,59122396361312),(59130774182936,59155274373755)⟩⟩
private theorem minor310Cell22Weight26Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (761729593/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (23417/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (23417/25000:ℚ))
  have h0 : (((761729593/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (23417/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight26Corner3 : MinorBoxPowers := ⟨⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(13161811766010,13166349566548),(13161811766010,13166349566548)⟩,⟨(8115574358127,8117698110746),(8115574358127,8117698110746)⟩,⟨(12272282929776,12280746623534),(12272282929776,12280746623534)⟩,⟨(80472085507924,80511211239123),(80516219640651,80555377125362)⟩⟩
private theorem minor310Cell22Weight26Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (761729593/5000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (23417/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (23417/25000:ℚ))
  have h0 : (((761729593/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (23417/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight26 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18017/25000:ℚ), (23417/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (761729593/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18017/25000:ℚ), (23417/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight26Corner0Sound p hp) (minor310Cell22Weight26Corner1Sound p hp) (minor310Cell22Weight26Corner2Sound p hp) (minor310Cell22Weight26Corner3Sound p hp)


private theorem minor310Cell22Weight27First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (9233/25000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (9233/25000 : ℝ)
  have h2 : (⟨(9233/25000:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9233/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (417715135823/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(16867378618963/2500000000000:ℚ), (8453915127717/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) (right:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16867378618963/2500000000000:ℚ), (68049036157559/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(626201431229/78125000000:ℚ), (81114451099811/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(416054116583/10000000000000:ℚ), (417715135823/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) (right:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1742434640249/10000000000000:ℚ), (1751061849371/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78402721347941/10000000000000:ℚ), (39686008229781/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78402721347941/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight27Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((9233/25000 : ℝ)^p+(91/50 : ℝ)^p) (9233/25000 : ℝ) := by
  let v0 : ℝ := (9233/25000 : ℝ)
  have h0 : (⟨(9233/25000:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9233/25000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(416054116583/10000000000000:ℚ), (417715135823/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) (right:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(16867378618963/2500000000000:ℚ), (8453915127717/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) (right:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13577113718487/2000000000000:ℚ), (68049036157559/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20162013871953/2500000000000:ℚ), (81114451099811/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1742434640249/10000000000000:ℚ), (1751061849371/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78896993638441/10000000000000:ℚ), (39686008229781/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78896993638441/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight27Data : MinorBoxPowers := ⟨⟨(416054116583,417715135823),(416054116583,417715135823)⟩,⟨(416054116583,417715135823),(416054116583,417715135823)⟩,⟨(67469514475852,67631321021736),(67469514475852,67631321021736)⟩,⟨(930439928616,937883977734),(930439928616,937883977734)⟩,⟨(255341155658555,255534072327487),(256383024550681,256576971913711)⟩⟩

private theorem minor310Cell22Weight27 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(143479/39062500 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight27First p hp y hy)
  have boundY : minorWeight p (9233/25000 : ℝ) y (91/50 : ℝ)≤minorWeight p (9233/25000 : ℝ) (9233/25000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (9233/25000 : ℝ) y,minorWeight_swap p (9233/25000 : ℝ) (9233/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(9233/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (9233/25000:ℚ)) (RatInterval.point_contains (9233/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell22Weight27Data.range (RatInterval.point (9233/25000:ℚ)) (RatInterval.point (9233/25000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((143479/39062500:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight28First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (9233/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (9233/25000 : ℝ)
  have h2 : (⟨(9233/25000:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9233/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(16867378618963/2500000000000:ℚ), (376013250301/31250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) (right:=powerIntervalFromScaled (109/50:ℚ) (119949737423729,120324240096320)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16867378618963/2500000000000:ℚ), (60162120048161/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(626201431229/78125000000:ℚ), (1120519485897/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(416054116583/10000000000000:ℚ), (417715135823/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) (right:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1742434640249/10000000000000:ℚ), (1751061849371/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78402721347941/10000000000000:ℚ), (141684059554567/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78402721347941/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight28Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((9233/25000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (9233/25000 : ℝ)
  have h0 : (⟨(9233/25000:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9233/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(416054116583/10000000000000:ℚ), (417715135823/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) (right:=powerIntervalFromScaled (9233/25000:ℚ) (416054116583,417715135823)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(416054116583/10000000000000:ℚ), (16708605433/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(988544581/20000000000:ℚ), (31119777619/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(16867378618963/2500000000000:ℚ), (8453915127717/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) (right:=powerIntervalFromScaled (91/50:ℚ) (67469514475852,67631321021736)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(70640581656217/2500000000000:ℚ), (141755248861559/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-141508112716309/5000000000000:ℚ), (-70516102545741/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-70516102545741/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight28Data : MinorBoxPowers := ⟨⟨(416054116583,417715135823),(416054116583,417715135823)⟩,⟨(67469514475852,67631321021736),(67469514475852,67631321021736)⟩,⟨(0,2),(0,2)⟩,⟨(6228009468082,6237913774180),(6228009468082,6237913774180)⟩,⟨(252723748939619,252914080660512),(253750818287920,253942163590978)⟩⟩

private theorem minor310Cell22Weight28 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(30853421/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (9233/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight28First p hp y hy)
  have boundY : minorWeight p (9233/25000 : ℝ) y (0 : ℝ)≤minorWeight p (9233/25000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (9233/25000 : ℝ) y,minorWeight_swap p (9233/25000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(9233/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (9233/25000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight28Data.range (RatInterval.point (9233/25000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((30853421/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight29Corner0 : MinorBoxPowers := ⟨⟨(6729903851108,6733244535914),(6729903851108,6733244535914)⟩,⟨(6729903851108,6733244535914),(6729903851108,6733244535914)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(7439529394280,7446917104957),(7439529394280,7446917104957)⟩,⟨(135102860923162,135184874101237),(135381109870286,135463356922638)⟩⟩
private theorem minor310Cell22Weight29Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (466816509/10000000000 : ℝ)≤minorWeight p (22083/25000 : ℝ) (22083/25000 : ℝ) (36483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22083/25000:ℚ))
    (RatInterval.point_contains (22083/25000:ℚ)) (RatInterval.point_contains (36483/25000:ℚ))
  have h0 : (((466816509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight29Corner0.range
    (RatInterval.point (22083/25000:ℚ)) (RatInterval.point (22083/25000:ℚ))
    (RatInterval.point (36483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight29Corner1 : MinorBoxPowers := ⟨⟨(6729903851108,6733244535914),(6729903851108,6733244535914)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(13520697450181,13534436199039),(13520697450181,13534436199039)⟩,⟨(288717478242538,288943885526935),(289409119864228,289636231061692)⟩⟩
private theorem minor310Cell22Weight29Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (466816509/10000000000 : ℝ)≤minorWeight p (22083/25000 : ℝ) (36483/25000 : ℝ) (36483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22083/25000:ℚ))
    (RatInterval.point_contains (36483/25000:ℚ)) (RatInterval.point_contains (36483/25000:ℚ))
  have h0 : (((466816509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight29Corner1.range
    (RatInterval.point (22083/25000:ℚ)) (RatInterval.point (36483/25000:ℚ))
    (RatInterval.point (36483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight29Corner2 : MinorBoxPowers := ⟨⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(6729903851108,6733244535914),(6729903851108,6733244535914)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(13520697450181,13534436199039),(13520697450181,13534436199039)⟩,⟨(288717478242538,288943885526935),(289409119864228,289636231061692)⟩⟩
private theorem minor310Cell22Weight29Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (466816509/10000000000 : ℝ)≤minorWeight p (36483/25000 : ℝ) (22083/25000 : ℝ) (36483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (36483/25000:ℚ))
    (RatInterval.point_contains (22083/25000:ℚ)) (RatInterval.point_contains (36483/25000:ℚ))
  have h0 : (((466816509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight29Corner2.range
    (RatInterval.point (36483/25000:ℚ)) (RatInterval.point (22083/25000:ℚ))
    (RatInterval.point (36483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight29Corner3 : MinorBoxPowers := ⟨⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(33366596083276,33417080602857),(33366596083276,33417080602857)⟩,⟨(24548314015434,24622654675797),(24548314015434,24622654675797)⟩,⟨(486467868175468,486908558343364),(487709711559620,488151816813254)⟩⟩
private theorem minor310Cell22Weight29Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (466816509/10000000000 : ℝ)≤minorWeight p (36483/25000 : ℝ) (36483/25000 : ℝ) (36483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (36483/25000:ℚ))
    (RatInterval.point_contains (36483/25000:ℚ)) (RatInterval.point_contains (36483/25000:ℚ))
  have h0 : (((466816509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight29Corner3.range
    (RatInterval.point (36483/25000:ℚ)) (RatInterval.point (36483/25000:ℚ))
    (RatInterval.point (36483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight29 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22083/25000:ℚ), (36483/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22083/25000:ℚ), (36483/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22083/25000:ℚ), (36483/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (466816509/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22083/25000:ℚ), (36483/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight29Corner0Sound p hp) (minor310Cell22Weight29Corner1Sound p hp) (minor310Cell22Weight29Corner2Sound p hp) (minor310Cell22Weight29Corner3Sound p hp)


private def minor310Cell22Weight30Corner0 : MinorBoxPowers := ⟨⟨(3261956632368,3266539087005),(3261956632368,3266539087005)⟩,⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(5766196952349,5776860184120),(5766196952349,5776860184120)⟩,⟨(43854494898212,43869609163962),(43895095446854,43910233176946)⟩⟩
private theorem minor310Cell22Weight30Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (556619513/5000000000 : ℝ)≤minorWeight p (52801/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (52801/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((556619513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight30Corner0.range
    (RatInterval.point (52801/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight30Corner1 : MinorBoxPowers := ⟨⟨(3261956632368,3266539087005),(3261956632368,3266539087005)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(7413174949907,7420624858802),(7413174949907,7420624858802)⟩,⟨(66504861644539,66534239852632),(66561627925918,66591044453828)⟩⟩
private theorem minor310Cell22Weight30Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (556619513/5000000000 : ℝ)≤minorWeight p (52801/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (52801/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((556619513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight30Corner1.range
    (RatInterval.point (52801/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight30Corner2 : MinorBoxPowers := ⟨⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(8276373360851,8281629143503),(8276373360851,8281629143503)⟩,⟨(61458148690949,61484166480166),(61494336155101,61520377705243)⟩⟩
private theorem minor310Cell22Weight30Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (556619513/5000000000 : ℝ)≤minorWeight p (71501/75000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (71501/75000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((556619513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight30Corner2.range
    (RatInterval.point (71501/75000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight30Corner3 : MinorBoxPowers := ⟨⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(10638108095912,10640323974671),(10638108095912,10640323974671)⟩,⟨(87048785820905,87092703967069),(87100152859014,87144108904160)⟩⟩
private theorem minor310Cell22Weight30Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (556619513/5000000000 : ℝ)≤minorWeight p (71501/75000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (71501/75000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((556619513/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight30Corner3.range
    (RatInterval.point (71501/75000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight30 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(52801/75000:ℚ), (71501/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (556619513/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight30Corner0Sound p hp) (minor310Cell22Weight30Corner1Sound p hp) (minor310Cell22Weight30Corner2Sound p hp) (minor310Cell22Weight30Corner3Sound p hp)


private def minor310Cell22Weight31Corner0 : MinorBoxPowers := ⟨⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(7676197077092,7683012360945),(7676197077092,7683012360945)⟩,⟨(39613742686010,39626455987077),(39636986961708,39649713144111)⟩⟩
private theorem minor310Cell22Weight31Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1454757949/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (71501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (71501/75000:ℚ))
  have h0 : (((1454757949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (71501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight31Corner1 : MinorBoxPowers := ⟨⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(9868721507903,9869159145107),(9868721507903,9869159145107)⟩,⟨(61458148690949,61484166480166),(61494336155101,61520377705243)⟩⟩
private theorem minor310Cell22Weight31Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1454757949/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (71501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (71501/75000:ℚ))
  have h0 : (((1454757949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (71501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight31Corner2 : MinorBoxPowers := ⟨⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(7018093157937,7021207961058),(7018093157937,7021207961058)⟩,⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(9868721507903,9869159145107),(9868721507903,9869159145107)⟩,⟨(61458148690949,61484166480166),(61494336155101,61520377705243)⟩⟩
private theorem minor310Cell22Weight31Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1454757949/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (71501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (71501/75000:ℚ))
  have h0 : (((1454757949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (71501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight31Corner3 : MinorBoxPowers := ⟨⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(13747981603673,13753473387575),(13747981603673,13753473387575)⟩,⟨(8585561844163,8587202759448),(8585561844163,8587202759448)⟩,⟨(12677358522361,12687488768522),(12677358522361,12687488768522)⟩,⟨(87048785820905,87092703967069),(87100152859014,87144108904160)⟩⟩
private theorem minor310Cell22Weight31Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1454757949/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (71501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (71501/75000:ℚ))
  have h0 : (((1454757949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (71501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight31 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(52801/75000:ℚ), (71501/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1454757949/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(52801/75000:ℚ), (71501/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight31Corner0Sound p hp) (minor310Cell22Weight31Corner1Sound p hp) (minor310Cell22Weight31Corner2Sound p hp) (minor310Cell22Weight31Corner3Sound p hp)


private theorem minor310Cell22Weight32First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (15037/37500 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (15037/37500 : ℝ)
  have h2 : (⟨(15037/37500:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15037/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (542972986139/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1599688679451/250000000000:ℚ), (32068369516021/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) (right:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1599688679451/250000000000:ℚ), (64679712018181/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76017206047511/10000000000000:ℚ), (9637277090709/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(108198375081/2000000000000:ℚ), (542972986139/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) (right:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(566418493549/2500000000000:ℚ), (455228551579/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4608816455601/625000000000:ℚ), (18708135687869/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4608816455601/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight32Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((15037/37500 : ℝ)^p+(179/100 : ℝ)^p) (15037/37500 : ℝ) := by
  let v0 : ℝ := (15037/37500 : ℝ)
  have h0 : (⟨(15037/37500:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15037/37500:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(108198375081/2000000000000:ℚ), (542972986139/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) (right:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1599688679451/250000000000:ℚ), (32068369516021/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) (right:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12905707810689/2000000000000:ℚ), (64679712018181/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19164976098873/2500000000000:ℚ), (9637277090709/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(566418493549/2500000000000:ℚ), (455228551579/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(74383761637597/10000000000000:ℚ), (18708135687869/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (74383761637597/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight32Data : MinorBoxPowers := ⟨⟨(540991875405,542972986139),(540991875405,542972986139)⟩,⟨(540991875405,542972986139),(540991875405,542972986139)⟩,⟨(63987547178040,64136739032042),(63987547178040,64136739032042)⟩,⟨(1132039961442,1140346196685),(1132039961442,1140346196685)⟩,⟨(235297906647315,235471193122132),(236232581255197,236406774539873)⟩⟩

private theorem minor310Cell22Weight32 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(48463933/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight32First p hp y hy)
  have boundY : minorWeight p (15037/37500 : ℝ) y (179/100 : ℝ)≤minorWeight p (15037/37500 : ℝ) (15037/37500 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (15037/37500 : ℝ) y,minorWeight_swap p (15037/37500 : ℝ) (15037/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(15037/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (15037/37500:ℚ)) (RatInterval.point_contains (15037/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell22Weight32Data.range (RatInterval.point (15037/37500:ℚ)) (RatInterval.point (15037/37500:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((48463933/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight33First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (15037/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (15037/37500 : ℝ)
  have h2 : (⟨(15037/37500:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15037/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1599688679451/250000000000:ℚ), (7855614352713/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) (right:=powerIntervalFromScaled (221/100:ℚ) (125291776906093,125689829643408)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1599688679451/250000000000:ℚ), (12568982964341/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(76017206047511/10000000000000:ℚ), (29964455386989/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(108198375081/2000000000000:ℚ), (542972986139/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) (right:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(566418493549/2500000000000:ℚ), (455228551579/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4608816455601/625000000000:ℚ), (147556602960749/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4608816455601/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight33Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((15037/37500 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (15037/37500 : ℝ)
  have h0 : (⟨(15037/37500:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (15037/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(108198375081/2000000000000:ℚ), (542972986139/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) (right:=powerIntervalFromScaled (15037/37500:ℚ) (540991875405,542972986139)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(108198375081/2000000000000:ℚ), (542972986141/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(642698347981/10000000000000:ℚ), (647223799481/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1599688679451/250000000000:ℚ), (32068369516021/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) (right:=powerIntervalFromScaled (179/100:ℚ) (63987547178040,64136739032042)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(267979847581631/10000000000000:ℚ), (268861210022321/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-13410925583717/500000000000:ℚ), (-5346652475643/200000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-5346652475643/200000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight33Data : MinorBoxPowers := ⟨⟨(540991875405,542972986139),(540991875405,542972986139)⟩,⟨(63987547178040,64136739032042),(63987547178040,64136739032042)⟩,⟨(0,2),(0,2)⟩,⟨(6734908376955,6743847796284),(6734908376955,6743847796284)⟩,⟨(232008404668329,232178506621193),(232925714148783,233096703048812)⟩⟩

private theorem minor310Cell22Weight33 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(58134513/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (15037/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight33First p hp y hy)
  have boundY : minorWeight p (15037/37500 : ℝ) y (0 : ℝ)≤minorWeight p (15037/37500 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (15037/37500 : ℝ) y,minorWeight_swap p (15037/37500 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(15037/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (15037/37500:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight33Data.range (RatInterval.point (15037/37500:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((58134513/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight34Corner0 : MinorBoxPowers := ⟨⟨(5659334731307,5663373438603),(5659334731307,5663373438603)⟩,⟨(5659334731307,5663373438603),(5659334731307,5663373438603)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(6536549899500,6545882668359),(6536549899500,6545882668359)⟩,⟨(141889710143723,141977465305915),(142230081674128,142318126831452)⟩⟩
private theorem minor310Cell22Weight34Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (199054631/5000000000 : ℝ)≤minorWeight p (62749/75000 : ℝ) (62749/75000 : ℝ) (112949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62749/75000:ℚ))
    (RatInterval.point_contains (62749/75000:ℚ)) (RatInterval.point_contains (112949/75000:ℚ))
  have h0 : (((199054631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight34Corner0.range
    (RatInterval.point (62749/75000:ℚ)) (RatInterval.point (62749/75000:ℚ))
    (RatInterval.point (112949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight34Corner1 : MinorBoxPowers := ⟨⟨(5659334731307,5663373438603),(5659334731307,5663373438603)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(13159385418635,13171555726430),(13159385418635,13171555726430)⟩,⟨(329403365785465,329671808997523),(330277719457202,330547079459399)⟩⟩
private theorem minor310Cell22Weight34Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (199054631/5000000000 : ℝ)≤minorWeight p (62749/75000 : ℝ) (112949/75000 : ℝ) (112949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62749/75000:ℚ))
    (RatInterval.point_contains (112949/75000:ℚ)) (RatInterval.point_contains (112949/75000:ℚ))
  have h0 : (((199054631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight34Corner1.range
    (RatInterval.point (62749/75000:ℚ)) (RatInterval.point (112949/75000:ℚ))
    (RatInterval.point (112949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight34Corner2 : MinorBoxPowers := ⟨⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(5659334731307,5663373438603),(5659334731307,5663373438603)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(13159385418635,13171555726430),(13159385418635,13171555726430)⟩,⟨(329403365785465,329671808997523),(330277719457202,330547079459399)⟩⟩
private theorem minor310Cell22Weight34Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (199054631/5000000000 : ℝ)≤minorWeight p (112949/75000 : ℝ) (62749/75000 : ℝ) (112949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (112949/75000:ℚ))
    (RatInterval.point_contains (62749/75000:ℚ)) (RatInterval.point_contains (112949/75000:ℚ))
  have h0 : (((199054631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight34Corner2.range
    (RatInterval.point (112949/75000:ℚ)) (RatInterval.point (62749/75000:ℚ))
    (RatInterval.point (112949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight34Corner3 : MinorBoxPowers := ⟨⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(36888734135405,36949199751339),(36888734135405,36949199751339)⟩,⟨(26454709528066,26541506287233),(26454709528066,26541506287233)⟩,⟨(576165519021929,576710214407341),(577759000851044,578305574984128)⟩⟩
private theorem minor310Cell22Weight34Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (199054631/5000000000 : ℝ)≤minorWeight p (112949/75000 : ℝ) (112949/75000 : ℝ) (112949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (112949/75000:ℚ))
    (RatInterval.point_contains (112949/75000:ℚ)) (RatInterval.point_contains (112949/75000:ℚ))
  have h0 : (((199054631/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight34Corner3.range
    (RatInterval.point (112949/75000:ℚ)) (RatInterval.point (112949/75000:ℚ))
    (RatInterval.point (112949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight34 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62749/75000:ℚ), (112949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(62749/75000:ℚ), (112949/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62749/75000:ℚ), (112949/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (199054631/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62749/75000:ℚ), (112949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight34Corner0Sound p hp) (minor310Cell22Weight34Corner1Sound p hp) (minor310Cell22Weight34Corner2Sound p hp) (minor310Cell22Weight34Corner3Sound p hp)


private def minor310Cell22Weight35Corner0 : MinorBoxPowers := ⟨⟨(3021796766449,3026331852084),(3021796766449,3026331852084)⟩,⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(5492081022656,5503136707637),(5492081022656,5503136707637)⟩,⟨(43839363542409,43854469065512),(43883820104141,43898951316977)⟩⟩
private theorem minor310Cell22Weight35Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (260845663/2500000000 : ℝ)≤minorWeight p (51551/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51551/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260845663/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight35Corner0.range
    (RatInterval.point (51551/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight35Corner1 : MinorBoxPowers := ⟨⟨(3021796766449,3026331852084),(3021796766449,3026331852084)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(7321186553968,7328851096075),(7321186553968,7328851096075)⟩,⟨(70070571696482,70102378474433),(70135948554247,70167800261602)⟩⟩
private theorem minor310Cell22Weight35Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (260845663/2500000000 : ℝ)≤minorWeight p (51551/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51551/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260845663/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight35Corner1.range
    (RatInterval.point (51551/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight35Corner2 : MinorBoxPowers := ⟨⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(8280610715596,8285854957144),(8280610715596,8285854957144)⟩,⟨(64034649463321,64062371247683),(64074197513500,64101945644340)⟩⟩
private theorem minor310Cell22Weight35Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (260845663/2500000000 : ℝ)≤minorWeight p (72751/75000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72751/75000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260845663/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight35Corner2.range
    (RatInterval.point (72751/75000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight35Corner3 : MinorBoxPowers := ⟨⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(11034760793838,11038419786524),(11034760793838,11038419786524)⟩,⟨(94059596508964,94108750958024),(94118888452709,94168087719440)⟩⟩
private theorem minor310Cell22Weight35Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (260845663/2500000000 : ℝ)≤minorWeight p (72751/75000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72751/75000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((260845663/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight35Corner3.range
    (RatInterval.point (72751/75000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight35 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51551/75000:ℚ), (72751/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (260845663/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight35Corner0Sound p hp) (minor310Cell22Weight35Corner1Sound p hp) (minor310Cell22Weight35Corner2Sound p hp) (minor310Cell22Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell22Weight36Corner0 : MinorBoxPowers := ⟨⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(7373041704068,7380585727159),(7373041704068,7380585727159)⟩,⟨(38881676032670,38893985280096),(38904851660321,38917173650244)⟩⟩
private theorem minor310Cell22Weight36Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1390075121/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (72751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (72751/75000:ℚ))
  have h0 : (((1390075121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (72751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight36Corner1 : MinorBoxPowers := ⟨⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(9828590212523,9829160471536),(9828590212523,9829160471536)⟩,⟨(64034649463321,64062371247683),(64074197513500,64101945644340)⟩⟩
private theorem minor310Cell22Weight36Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1390075121/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (72751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (72751/75000:ℚ))
  have h0 : (((1390075121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (72751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight36Corner2 : MinorBoxPowers := ⟨⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(6649495393648,6652896372754),(6649495393648,6652896372754)⟩,⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(9828590212523,9829160471536),(9828590212523,9829160471536)⟩,⟨(64034649463321,64062371247683),(64074197513500,64101945644340)⟩⟩
private theorem minor310Cell22Weight36Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1390075121/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (72751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (72751/75000:ℚ))
  have h0 : (((1390075121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (72751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight36Corner3 : MinorBoxPowers := ⟨⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(14351822559230,14358329926794),(14351822559230,14358329926794)⟩,⟨(9073909237297,9075014342021),(9073909237297,9075014342021)⟩,⟨(13090071594139,13101944820472),(13090071594139,13101944820472)⟩,⟨(94059596508964,94108750958024),(94118888452709,94168087719440)⟩⟩
private theorem minor310Cell22Weight36Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (1390075121/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (72751/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (72751/75000:ℚ))
  have h0 : (((1390075121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (72751/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight36 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51551/75000:ℚ), (72751/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1390075121/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51551/75000:ℚ), (72751/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight36Corner0Sound p hp) (minor310Cell22Weight36Corner1Sound p hp) (minor310Cell22Weight36Corner2Sound p hp) (minor310Cell22Weight36Corner3Sound p hp)


private theorem minor310Cell22Weight37First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (32449/75000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (32449/75000 : ℝ)
  have h2 : (⟨(32449/75000:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32449/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (691854057509/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60630951665769/10000000000000:ℚ), (3038410442549/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) (right:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60630951665769/10000000000000:ℚ), (61460062908489/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72029570578933/10000000000000:ℚ), (73260394986919/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(689539345809/10000000000000:ℚ), (691854057509/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) (right:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(360973847531/1250000000000:ℚ), (1450126104539/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13825863673971/2000000000000:ℚ), (70372604206671/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13825863673971/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight37Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((32449/75000 : ℝ)^p+(44/25 : ℝ)^p) (32449/75000 : ℝ) := by
  let v0 : ℝ := (32449/75000 : ℝ)
  have h0 : (⟨(32449/75000:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32449/75000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(689539345809/10000000000000:ℚ), (691854057509/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) (right:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(60630951665769/10000000000000:ℚ), (3038410442549/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) (right:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(30660245505789/5000000000000:ℚ), (61460062908489/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(36424371660877/5000000000000:ℚ), (73260394986919/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(360973847531/1250000000000:ℚ), (1450126104539/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17487122778169/2500000000000:ℚ), (70372604206671/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17487122778169/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight37Data : MinorBoxPowers := ⟨⟨(689539345809,691854057509),(689539345809,691854057509)⟩,⟨(689539345809,691854057509),(689539345809,691854057509)⟩,⟨(60630951665769,60768208850980),(60630951665769,60768208850980)⟩,⟨(1356931389013,1366056834352),(1356931389013,1366056834352)⟩,⟨(216943862675094,217099522317202),(217781601361542,217938057882421)⟩⟩

private theorem minor310Cell22Weight37 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(31484109/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight37First p hp y hy)
  have boundY : minorWeight p (32449/75000 : ℝ) y (44/25 : ℝ)≤minorWeight p (32449/75000 : ℝ) (32449/75000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (32449/75000 : ℝ) y,minorWeight_swap p (32449/75000 : ℝ) (32449/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(32449/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (32449/75000:ℚ)) (RatInterval.point_contains (32449/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell22Weight37Data.range (RatInterval.point (32449/75000:ℚ)) (RatInterval.point (32449/75000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((31484109/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight38First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (32449/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (32449/75000 : ℝ)
  have h2 : (⟨(32449/75000:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32449/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60630951665769/10000000000000:ℚ), (65608737211537/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) (right:=powerIntervalFromScaled (56/25:ℚ) (130794861538538,131217474423074)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60630951665769/10000000000000:ℚ), (32804368605769/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72029570578933/10000000000000:ℚ), (156411229512307/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(689539345809/10000000000000:ℚ), (691854057509/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) (right:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(360973847531/1250000000000:ℚ), (1450126104539/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13825863673971/2000000000000:ℚ), (153523438732059/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13825863673971/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight38Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((32449/75000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (32449/75000 : ℝ)
  have h0 : (⟨(32449/75000:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (32449/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(689539345809/10000000000000:ℚ), (691854057509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) (right:=powerIntervalFromScaled (32449/75000:ℚ) (689539345809,691854057509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(689539345809/10000000000000:ℚ), (691854057511/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(819172742821/10000000000000:ℚ), (412345018277/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(60630951665769/10000000000000:ℚ), (3038410442549/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) (right:=powerIntervalFromScaled (44/25:ℚ) (60630951665769,60768208850980)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(3174030319703/125000000000:ℚ), (254740331503309/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-31740144845061/1250000000000:ℚ), (-126548867769843/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-126548867769843/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight38Data : MinorBoxPowers := ⟨⟨(689539345809,691854057509),(689539345809,691854057509)⟩,⟨(60630951665769,60768208850980),(60630951665769,60768208850980)⟩,⟨(0,2),(0,2)⟩,⟨(7226533902282,7234415254104),(7226533902282,7234415254104)⟩,⟨(212891362035222,213043177543536),(213709130478430,213861720269511)⟩⟩

private theorem minor310Cell22Weight38 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(339817229/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (32449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight38First p hp y hy)
  have boundY : minorWeight p (32449/75000 : ℝ) y (0 : ℝ)≤minorWeight p (32449/75000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (32449/75000 : ℝ) y,minorWeight_swap p (32449/75000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(32449/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (32449/75000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight38Data.range (RatInterval.point (32449/75000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((339817229/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight39Corner0 : MinorBoxPowers := ⟨⟨(4711967412735,4716412690187),(4711967412735,4716412690187)⟩,⟨(4711967412735,4716412690187),(4711967412735,4716412690187)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(5700664877726,5711425983735),(5700664877726,5711425983735)⟩,⟨(151317144424712,151413000585481),(151727552217161,151823764217863)⟩⟩
private theorem minor310Cell22Weight39Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (168504223/5000000000 : ℝ)≤minorWeight p (59249/75000 : ℝ) (59249/75000 : ℝ) (116449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59249/75000:ℚ))
    (RatInterval.point_contains (59249/75000:ℚ)) (RatInterval.point_contains (116449/75000:ℚ))
  have h0 : (((168504223/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight39Corner0.range
    (RatInterval.point (59249/75000:ℚ)) (RatInterval.point (59249/75000:ℚ))
    (RatInterval.point (116449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight39Corner1 : MinorBoxPowers := ⟨⟨(4711967412735,4716412690187),(4711967412735,4716412690187)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(12745849394012,12756265787674),(12745849394012,12756265787674)⟩,⟨(376794209613252,377113088962724),(377885578457933,378205636407498)⟩⟩
private theorem minor310Cell22Weight39Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (168504223/5000000000 : ℝ)≤minorWeight p (59249/75000 : ℝ) (116449/75000 : ℝ) (116449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59249/75000:ℚ))
    (RatInterval.point_contains (116449/75000:ℚ)) (RatInterval.point_contains (116449/75000:ℚ))
  have h0 : (((168504223/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight39Corner1.range
    (RatInterval.point (59249/75000:ℚ)) (RatInterval.point (116449/75000:ℚ))
    (RatInterval.point (116449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight39Corner2 : MinorBoxPowers := ⟨⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(4711967412735,4716412690187),(4711967412735,4716412690187)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(12745849394012,12756265787674),(12745849394012,12756265787674)⟩,⟨(376794209613252,377113088962724),(377885578457933,378205636407498)⟩⟩
private theorem minor310Cell22Weight39Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (168504223/5000000000 : ℝ)≤minorWeight p (116449/75000 : ℝ) (59249/75000 : ℝ) (116449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (116449/75000:ℚ))
    (RatInterval.point_contains (59249/75000:ℚ)) (RatInterval.point_contains (116449/75000:ℚ))
  have h0 : (((168504223/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight39Corner2.range
    (RatInterval.point (116449/75000:ℚ)) (RatInterval.point (59249/75000:ℚ))
    (RatInterval.point (116449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight39Corner3 : MinorBoxPowers := ⟨⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(40657952676902,40729568027595),(40657952676902,40729568027595)⟩,⟨(28444153393133,28544445312249),(28444153393133,28544445312249)⟩,⟨(678886852852323,679554645886840),(680904574919728,681574824192284)⟩⟩
private theorem minor310Cell22Weight39Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (168504223/5000000000 : ℝ)≤minorWeight p (116449/75000 : ℝ) (116449/75000 : ℝ) (116449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (116449/75000:ℚ))
    (RatInterval.point_contains (116449/75000:ℚ)) (RatInterval.point_contains (116449/75000:ℚ))
  have h0 : (((168504223/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight39Corner3.range
    (RatInterval.point (116449/75000:ℚ)) (RatInterval.point (116449/75000:ℚ))
    (RatInterval.point (116449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight39 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59249/75000:ℚ), (116449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59249/75000:ℚ), (116449/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59249/75000:ℚ), (116449/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (168504223/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59249/75000:ℚ), (116449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight39Corner0Sound p hp) (minor310Cell22Weight39Corner1Sound p hp) (minor310Cell22Weight39Corner2Sound p hp) (minor310Cell22Weight39Corner3Sound p hp)


private def minor310Cell22Weight40Corner0 : MinorBoxPowers := ⟨⟨(2794068281964,2798536360017),(2794068281964,2798536360017)⟩,⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(5225519876845,5236913230317),(5225519876845,5236913230317)⟩,⟨(43959413300309,43974588219649),(44007813990449,44023016910044)⟩⟩
private theorem minor310Cell22Weight40Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (976114907/10000000000 : ℝ)≤minorWeight p (16767/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (16767/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((976114907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight40Corner0.range
    (RatInterval.point (16767/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight40Corner1 : MinorBoxPowers := ⟨⟨(2794068281964,2798536360017),(2794068281964,2798536360017)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(7223727768285,7231615484704),(7223727768285,7231615484704)⟩,⟨(73895611500529,73930070492874),(73970380070221,74004891373959)⟩⟩
private theorem minor310Cell22Weight40Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (976114907/10000000000 : ℝ)≤minorWeight p (16767/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (16767/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((976114907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight40Corner1.range
    (RatInterval.point (16767/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight40Corner2 : MinorBoxPowers := ⟨⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(8279066665398,8284315113251),(8279066665398,8284315113251)⟩,⟨(66837422259995,66867025122128),(66880368102017,66910000003453)⟩⟩
private theorem minor310Cell22Weight40Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (976114907/10000000000 : ℝ)≤minorWeight p (24667/25000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (24667/25000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((976114907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight40Corner2.range
    (RatInterval.point (24667/25000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight40Corner3 : MinorBoxPowers := ⟨⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(11439750635223,11444932786752),(11439750635223,11444932786752)⟩,⟨(101526456695814,101581322032955),(101594409989401,101649327902411)⟩⟩
private theorem minor310Cell22Weight40Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (976114907/10000000000 : ℝ)≤minorWeight p (24667/25000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (24667/25000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((976114907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight40Corner3.range
    (RatInterval.point (24667/25000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight40 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(16767/25000:ℚ), (24667/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (976114907/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight40Corner0Sound p hp) (minor310Cell22Weight40Corner1Sound p hp) (minor310Cell22Weight40Corner2Sound p hp) (minor310Cell22Weight40Corner3Sound p hp)


private def minor310Cell22Weight41Corner0 : MinorBoxPowers := ⟨⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(7076954447850,7085169939024),(7076954447850,7085169939024)⟩,⟨(38288407595113,38300391752076),(38311181723365,38323178320398)⟩⟩
private theorem minor310Cell22Weight41Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (53164979/400000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (24667/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24667/25000:ℚ))
  have h0 : (((53164979/400000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24667/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight41Corner1 : MinorBoxPowers := ⟨⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(9783139967823,9783859764218),(9783139967823,9783859764218)⟩,⟨(66837422259995,66867025122128),(66880368102017,66910000003453)⟩⟩
private theorem minor310Cell22Weight41Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (53164979/400000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (24667/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24667/25000:ℚ))
  have h0 : (((53164979/400000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24667/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight41Corner2 : MinorBoxPowers := ⟨⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(6294415606334,6298068075571),(6294415606334,6298068075571)⟩,⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(9783139967823,9783859764218),(9783139967823,9783859764218)⟩,⟨(66837422259995,66867025122128),(66880368102017,66910000003453)⟩⟩
private theorem minor310Cell22Weight41Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (53164979/400000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (24667/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (24667/25000:ℚ))
  have h0 : (((53164979/400000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (24667/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight41Corner3 : MinorBoxPowers := ⟨⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(14973619970108,14981206488115),(14973619970108,14981206488115)⟩,⟨(9580999772630,9581513692346),(9580999772630,9581513692346)⟩,⟨(13510460964194,13524154823282),(13510460964194,13524154823282)⟩,⟨(101526456695814,101581322032955),(101594409989401,101649327902411)⟩⟩
private theorem minor310Cell22Weight41Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (53164979/400000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (24667/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (24667/25000:ℚ))
  have h0 : (((53164979/400000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (24667/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight41 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(16767/25000:ℚ), (24667/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (53164979/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(16767/25000:ℚ), (24667/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight41Corner0Sound p hp) (minor310Cell22Weight41Corner1Sound p hp) (minor310Cell22Weight41Corner2Sound p hp) (minor310Cell22Weight41Corner3Sound p hp)


private theorem minor310Cell22Weight42First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (1451/3125 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (1451/3125 : ℝ)
  have h2 : (⟨(1451/3125:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1451/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (866590336309/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11479447136483/2000000000000:ℚ), (7190402044003/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) (right:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11479447136483/2000000000000:ℚ), (58389806688333/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68187915990709/10000000000000:ℚ), (69600649572493/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(863935084873/10000000000000:ℚ), (866590336309/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) (right:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(452270016931/1250000000000:ℚ), (227046668113/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64555169300901/10000000000000:ℚ), (13196497887409/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64555169300901/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight42Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((1451/3125 : ℝ)^p+(173/100 : ℝ)^p) (1451/3125 : ℝ) := by
  let v0 : ℝ := (1451/3125 : ℝ)
  have h0 : (⟨(1451/3125:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1451/3125:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(863935084873/10000000000000:ℚ), (866590336309/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) (right:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11479447136483/2000000000000:ℚ), (7190402044003/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) (right:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7282646345911/1250000000000:ℚ), (58389806688333/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34607135435769/5000000000000:ℚ), (69600649572493/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(452270016931/1250000000000:ℚ), (227046668113/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6558152418173/1000000000000:ℚ), (13196497887409/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6558152418173/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight42Data : MinorBoxPowers := ⟨⟨(863935084873,866590336309),(863935084873,866590336309)⟩,⟨(863935084873,866590336309),(863935084873,866590336309)⟩,⟨(57397235682415,57523216352024),(57397235682415,57523216352024)⟩,⟨(1605804459130,1615690310402),(1605804459130,1615690310402)⟩,⟨(200196882108930,200336773975758),(200947108932302,201087700362075)⟩⟩

private theorem minor310Cell22Weight42 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(80705069/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight42First p hp y hy)
  have boundY : minorWeight p (1451/3125 : ℝ) y (173/100 : ℝ)≤minorWeight p (1451/3125 : ℝ) (1451/3125 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (1451/3125 : ℝ) y,minorWeight_swap p (1451/3125 : ℝ) (1451/3125 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(1451/3125 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (1451/3125:ℚ)) (RatInterval.point_contains (1451/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell22Weight42Data.range (RatInterval.point (1451/3125:ℚ)) (RatInterval.point (1451/3125:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((80705069/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight43First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (1451/3125 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (1451/3125 : ℝ)
  have h2 : (⟨(1451/3125:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1451/3125:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11479447136483/2000000000000:ℚ), (68454900019837/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) (right:=powerIntervalFromScaled (227/100:ℚ) (136461591734322,136909800039674)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11479447136483/2000000000000:ℚ), (34227450009919/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68187915990709/10000000000000:ℚ), (81598240823647/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(863935084873/10000000000000:ℚ), (866590336309/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) (right:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(452270016931/1250000000000:ℚ), (227046668113/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64555169300901/10000000000000:ℚ), (79789160755923/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64555169300901/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight43Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((1451/3125 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (1451/3125 : ℝ)
  have h0 : (⟨(1451/3125:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1451/3125:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(863935084873/10000000000000:ℚ), (866590336309/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) (right:=powerIntervalFromScaled (1451/3125:ℚ) (863935084873,866590336309)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(863935084873/10000000000000:ℚ), (866590336311/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1026354880829/10000000000000:ℚ), (1032975680883/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11479447136483/2000000000000:ℚ), (7190402044003/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) (right:=powerIntervalFromScaled (173/100:ℚ) (57397235682415,57523216352024)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(120189811518977/5000000000000:ℚ), (48227464589537/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-30013871008357/1250000000000:ℚ), (-239346647357071/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-239346647357071/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight43Data : MinorBoxPowers := ⟨⟨(863935084873,866590336309),(863935084873,866590336309)⟩,⟨(57397235682415,57523216352024),(57397235682415,57523216352024)⟩,⟨(0,2),(0,2)⟩,⟨(7701889522345,7708641180569),(7701889522345,7708641180569)⟩,⟨(195288697078187,195424028513540),(196016359522659,196152365264385)⟩⟩

private theorem minor310Cell22Weight43 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(78946107/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (1451/3125:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight43First p hp y hy)
  have boundY : minorWeight p (1451/3125 : ℝ) y (0 : ℝ)≤minorWeight p (1451/3125 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (1451/3125 : ℝ) y,minorWeight_swap p (1451/3125 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(1451/3125 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (1451/3125:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight43Data.range (RatInterval.point (1451/3125:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((78946107/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight44Corner0 : MinorBoxPowers := ⟨⟨(3879655931571,3884261931836),(3879655931571,3884261931836)⟩,⟨(3879655931571,3884261931836),(3879655931571,3884261931836)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(4930411306372,4942125209220),(4930411306372,4942125209220)⟩,⟨(163539155387124,163645716830131),(164029671177281,164136666822386)⟩⟩
private theorem minor310Cell22Weight44Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (283388693/10000000000 : ℝ)≤minorWeight p (18583/25000 : ℝ) (18583/25000 : ℝ) (39983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (18583/25000:ℚ))
    (RatInterval.point_contains (18583/25000:ℚ)) (RatInterval.point_contains (39983/25000:ℚ))
  have h0 : (((283388693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight44Corner0.range
    (RatInterval.point (18583/25000:ℚ)) (RatInterval.point (18583/25000:ℚ))
    (RatInterval.point (39983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight44Corner1 : MinorBoxPowers := ⟨⟨(3879655931571,3884261931836),(3879655931571,3884261931836)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(12280953572785,12289452470903),(12280953572785,12289452470903)⟩,⟨(431631948699220,432010919396691),(432980277402936,433360746985374)⟩⟩
private theorem minor310Cell22Weight44Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (283388693/10000000000 : ℝ)≤minorWeight p (18583/25000 : ℝ) (39983/25000 : ℝ) (39983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (18583/25000:ℚ))
    (RatInterval.point_contains (39983/25000:ℚ)) (RatInterval.point_contains (39983/25000:ℚ))
  have h0 : (((283388693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight44Corner1.range
    (RatInterval.point (18583/25000:ℚ)) (RatInterval.point (39983/25000:ℚ))
    (RatInterval.point (39983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight44Corner2 : MinorBoxPowers := ⟨⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(3879655931571,3884261931836),(3879655931571,3884261931836)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(12280953572785,12289452470903),(12280953572785,12289452470903)⟩,⟨(431631948699220,432010919396691),(432980277402936,433360746985374)⟩⟩
private theorem minor310Cell22Weight44Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (283388693/10000000000 : ℝ)≤minorWeight p (39983/25000 : ℝ) (18583/25000 : ℝ) (39983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (39983/25000:ℚ))
    (RatInterval.point_contains (18583/25000:ℚ)) (RatInterval.point_contains (39983/25000:ℚ))
  have h0 : (((283388693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight44Corner2.range
    (RatInterval.point (39983/25000:ℚ)) (RatInterval.point (18583/25000:ℚ))
    (RatInterval.point (39983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight44Corner3 : MinorBoxPowers := ⟨⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(44683373504459,44767381789714),(44683373504459,44767381789714)⟩,⟨(30517604122126,30632463023790),(30517604122126,30632463023790)⟩,⟨(796044646591565,796857253210468),(798570072249707,799385847042179)⟩⟩
private theorem minor310Cell22Weight44Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (283388693/10000000000 : ℝ)≤minorWeight p (39983/25000 : ℝ) (39983/25000 : ℝ) (39983/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (39983/25000:ℚ))
    (RatInterval.point_contains (39983/25000:ℚ)) (RatInterval.point_contains (39983/25000:ℚ))
  have h0 : (((283388693/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight44Corner3.range
    (RatInterval.point (39983/25000:ℚ)) (RatInterval.point (39983/25000:ℚ))
    (RatInterval.point (39983/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight44 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18583/25000:ℚ), (39983/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18583/25000:ℚ), (39983/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18583/25000:ℚ), (39983/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (283388693/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(18583/25000:ℚ), (39983/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight44Corner0Sound p hp) (minor310Cell22Weight44Corner1Sound p hp) (minor310Cell22Weight44Corner2Sound p hp) (minor310Cell22Weight44Corner3Sound p hp)


private def minor310Cell22Weight45Corner0 : MinorBoxPowers := ⟨⟨(2578412718258,2582795899848),(2578412718258,2582795899848)⟩,⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(4966455968371,4978133824589),(4966455968371,4978133824589)⟩,⟨(44214025019836,44229347373413),(44266488586634,44281841362067)⟩⟩
private theorem minor310Cell22Weight45Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (455796447/5000000000 : ℝ)≤minorWeight p (49051/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (49051/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((455796447/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight45Corner0.range
    (RatInterval.point (49051/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight45Corner1 : MinorBoxPowers := ⟨⟨(2578412718258,2582795899848),(2578412718258,2582795899848)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(7120837181482,7128955732166),(7120837181482,7128955732166)⟩,⟨(77991805229122,78029155622397),(78076813336886,78114224276153)⟩⟩
private theorem minor310Cell22Weight45Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (455796447/5000000000 : ℝ)≤minorWeight p (49051/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (49051/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((455796447/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight45Corner1.range
    (RatInterval.point (49051/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight45Corner2 : MinorBoxPowers := ⟨⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(8271741731373,8277010120693),(8271741731373,8277010120693)⟩,⟨(69876561553004,69908235083794),(69923954330195,69955660399003)⟩⟩
private theorem minor310Cell22Weight45Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (455796447/5000000000 : ℝ)≤minorWeight p (75251/75000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (75251/75000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((455796447/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight45Corner2.range
    (RatInterval.point (75251/75000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight45Corner3 : MinorBoxPowers := ⟨⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(11853124247814,11859911061631),(11853124247814,11859911061631)⟩,⟨(109471476916167,109532559441710),(109550081007491,109611225731512)⟩⟩
private theorem minor310Cell22Weight45Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (455796447/5000000000 : ℝ)≤minorWeight p (75251/75000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (75251/75000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((455796447/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight45Corner3.range
    (RatInterval.point (75251/75000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight45 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(49051/75000:ℚ), (75251/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (455796447/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight45Corner0Sound p hp) (minor310Cell22Weight45Corner1Sound p hp) (minor310Cell22Weight45Corner2Sound p hp) (minor310Cell22Weight45Corner3Sound p hp)


private def minor310Cell22Weight46Corner0 : MinorBoxPowers := ⟨⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(6787888797853,6796719820813),(6787888797853,6796719820813)⟩,⟨(37830571400129,37842306142767),(37853402417085,37865149566836)⟩⟩
private theorem minor310Cell22Weight46Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (317909161/2500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (75251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75251/75000:ℚ))
  have h0 : (((317909161/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight46Corner1 : MinorBoxPowers := ⟨⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(9732382858790,9733268817961),(9732382858790,9733268817961)⟩,⟨(69876561553004,69908235083794),(69923954330195,69955660399003)⟩⟩
private theorem minor310Cell22Weight46Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (317909161/2500000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (75251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75251/75000:ℚ))
  have h0 : (((317909161/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight46Corner2 : MinorBoxPowers := ⟨⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(5952579589374,5956450474875),(5952579589374,5956450474875)⟩,⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(9732382858790,9733268817961),(9732382858790,9733268817961)⟩,⟨(69876561553004,69908235083794),(69923954330195,69955660399003)⟩⟩
private theorem minor310Cell22Weight46Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (317909161/2500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (75251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (75251/75000:ℚ))
  have h0 : (((317909161/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (75251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight46Corner3 : MinorBoxPowers := ⟨⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(15613659893121,15622391115219),(15613659893121,15622391115219)⟩,⟨(10107082876566,10107217951722),(10107082876566,10107217951722)⟩,⟨(13938565128517,13954158491820),(13938565128517,13954158491820)⟩,⟨(109471476916167,109532559441710),(109550081007491,109611225731512)⟩⟩
private theorem minor310Cell22Weight46Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (317909161/2500000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (75251/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (75251/75000:ℚ))
  have h0 : (((317909161/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (75251/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight46 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(49051/75000:ℚ), (75251/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (317909161/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(49051/75000:ℚ), (75251/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight46Corner0Sound p hp) (minor310Cell22Weight46Corner1Sound p hp) (minor310Cell22Weight46Corner2Sound p hp) (minor310Cell22Weight46Corner3Sound p hp)


private theorem minor310Cell22Weight47First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (37199/75000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (37199/75000 : ℝ)
  have h2 : (⟨(37199/75000:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37199/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1069444781411/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54283914945783/10000000000000:ℚ), (13599813905981/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) (right:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54283914945783/10000000000000:ℚ), (11093740081067/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6448929095559/1000000000000:ℚ), (1652967272079/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1066449378769/10000000000000:ℚ), (1069444781411/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) (right:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1116572499571/2500000000000:ℚ), (179324500947/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12001235686383/2000000000000:ℚ), (15413100221219/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12001235686383/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight47Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((37199/75000 : ℝ)^p+(17/10 : ℝ)^p) (37199/75000 : ℝ) := by
  let v0 : ℝ := (37199/75000 : ℝ)
  have h0 : (⟨(37199/75000:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37199/75000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1066449378769/10000000000000:ℚ), (1069444781411/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) (right:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54283914945783/10000000000000:ℚ), (13599813905981/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) (right:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6918795540569/1250000000000:ℚ), (11093740081067/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65756232817567/10000000000000:ℚ), (1652967272079/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1116572499571/2500000000000:ℚ), (179324500947/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15318280073473/2500000000000:ℚ), (15413100221219/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15318280073473/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight47Data : MinorBoxPowers := ⟨⟨(1066449378769,1069444781411),(1066449378769,1069444781411)⟩,⟨(1066449378769,1069444781411),(1066449378769,1069444781411)⟩,⟨(54283914945783,54399255623924),(54283914945783,54399255623924)⟩,⟨(1879318911959,1889890857795),(1879318911959,1889890857795)⟩,⟨(184977141687978,185102986806320),(185648484416457,185774943146766)⟩⟩

private theorem minor310Cell22Weight47 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(102168887/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight47First p hp y hy)
  have boundY : minorWeight p (37199/75000 : ℝ) y (17/10 : ℝ)≤minorWeight p (37199/75000 : ℝ) (37199/75000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (37199/75000 : ℝ) y,minorWeight_swap p (37199/75000 : ℝ) (37199/75000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(37199/75000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (37199/75000:ℚ)) (RatInterval.point_contains (37199/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell22Weight47Data.range (RatInterval.point (37199/75000:ℚ)) (RatInterval.point (37199/75000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((102168887/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell22Weight48First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (37199/75000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (37199/75000 : ℝ)
  have h2 : (⟨(37199/75000:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37199/75000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54283914945783/10000000000000:ℚ), (142769438858149/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) (right:=powerIntervalFromScaled (23/10:ℚ) (142294574462756,142769438858149)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54283914945783/10000000000000:ℚ), (142769438858151/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6448929095559/1000000000000:ℚ), (42545292779729/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1066449378769/10000000000000:ℚ), (1069444781411/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) (right:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1116572499571/2500000000000:ℚ), (179324500947/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(12001235686383/2000000000000:ℚ), (20714360140079/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (12001235686383/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight48Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((37199/75000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (37199/75000 : ℝ)
  have h0 : (⟨(37199/75000:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37199/75000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1066449378769/10000000000000:ℚ), (1069444781411/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) (right:=powerIntervalFromScaled (37199/75000:ℚ) (1066449378769,1069444781411)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1066449378769/10000000000000:ℚ), (1069444781413/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1266941861977/10000000000000:ℚ), (254955635889/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54283914945783/10000000000000:ℚ), (13599813905981/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) (right:=powerIntervalFromScaled (17/10:ℚ) (54283914945783,54399255623924)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(227341035792939/10000000000000:ℚ), (22804167957549/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-226774737713513/10000000000000:ℚ), (-113033128806747/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-113033128806747/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight48Data : MinorBoxPowers := ⟨⟨(1066449378769,1069444781411),(1066449378769,1069444781411)⟩,⟨(54283914945783,54399255623924),(54283914945783,54399255623924)⟩,⟨(0,2),(0,2)⟩,⟨(8160097659072,8165667290980),(8160097659072,8165667290980)⟩,⟨(179119015755825,179239530857579),(179765261619621,179886362540797)⟩⟩

private theorem minor310Cell22Weight48 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(22793971/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (37199/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight48First p hp y hy)
  have boundY : minorWeight p (37199/75000 : ℝ) y (0 : ℝ)≤minorWeight p (37199/75000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (37199/75000 : ℝ) y,minorWeight_swap p (37199/75000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(37199/75000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (37199/75000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight48Data.range (RatInterval.point (37199/75000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((22793971/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight49Corner0 : MinorBoxPowers := ⟨⟨(3154346284456,3158910356107),(3154346284456,3158910356107)⟩,⟨(3154346284456,3158910356107),(3154346284456,3158910356107)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(4224271850445,4236505020696),(4224271850445,4236505020696)⟩,⟨(178750806535219,178870988099857),(179333788879664,179454498612183)⟩⟩
private theorem minor310Cell22Weight49Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (235395149/10000000000 : ℝ)≤minorWeight p (52249/75000 : ℝ) (52249/75000 : ℝ) (123449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (52249/75000:ℚ))
    (RatInterval.point_contains (52249/75000:ℚ)) (RatInterval.point_contains (123449/75000:ℚ))
  have h0 : (((235395149/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight49Corner0.range
    (RatInterval.point (52249/75000:ℚ)) (RatInterval.point (52249/75000:ℚ))
    (RatInterval.point (123449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight49Corner1 : MinorBoxPowers := ⟨⟨(3154346284456,3158910356107),(3154346284456,3158910356107)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(11765714949102,11772158330662),(11765714949102,11772158330662)⟩,⟨(494715093834201,495165195518566),(496366557989598,496818548154230)⟩⟩
private theorem minor310Cell22Weight49Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (235395149/10000000000 : ℝ)≤minorWeight p (52249/75000 : ℝ) (123449/75000 : ℝ) (123449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (52249/75000:ℚ))
    (RatInterval.point_contains (123449/75000:ℚ)) (RatInterval.point_contains (123449/75000:ℚ))
  have h0 : (((235395149/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight49Corner1.range
    (RatInterval.point (52249/75000:ℚ)) (RatInterval.point (123449/75000:ℚ))
    (RatInterval.point (123449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight49Corner2 : MinorBoxPowers := ⟨⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(3154346284456,3158910356107),(3154346284456,3158910356107)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(11765714949102,11772158330662),(11765714949102,11772158330662)⟩,⟨(494715093834201,495165195518566),(496366557989598,496818548154230)⟩⟩
private theorem minor310Cell22Weight49Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (235395149/10000000000 : ℝ)≤minorWeight p (123449/75000 : ℝ) (52249/75000 : ℝ) (123449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (123449/75000:ℚ))
    (RatInterval.point_contains (52249/75000:ℚ)) (RatInterval.point_contains (123449/75000:ℚ))
  have h0 : (((235395149/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight49Corner2.range
    (RatInterval.point (123449/75000:ℚ)) (RatInterval.point (52249/75000:ℚ))
    (RatInterval.point (123449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight49Corner3 : MinorBoxPowers := ⟨⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(48974170117185,49071890633008),(48974170117185,49071890633008)⟩,⟨(32676002409380,32806532502754),(32676002409380,32806532502754)⟩,⟨(929156232404096,930138243415918),(932284800170823,933270848978490)⟩⟩
private theorem minor310Cell22Weight49Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (235395149/10000000000 : ℝ)≤minorWeight p (123449/75000 : ℝ) (123449/75000 : ℝ) (123449/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (123449/75000:ℚ))
    (RatInterval.point_contains (123449/75000:ℚ)) (RatInterval.point_contains (123449/75000:ℚ))
  have h0 : (((235395149/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight49Corner3.range
    (RatInterval.point (123449/75000:ℚ)) (RatInterval.point (123449/75000:ℚ))
    (RatInterval.point (123449/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight49 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(52249/75000:ℚ), (123449/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(52249/75000:ℚ), (123449/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(52249/75000:ℚ), (123449/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (235395149/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(52249/75000:ℚ), (123449/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight49Corner0Sound p hp) (minor310Cell22Weight49Corner1Sound p hp) (minor310Cell22Weight49Corner2Sound p hp) (minor310Cell22Weight49Corner3Sound p hp)


private def minor310Cell22Weight50Corner0 : MinorBoxPowers := ⟨⟨(2374473321214,2378755423541),(2374473321214,2378755423541)⟩,⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(4714831056595,4726741879823),(4714831056595,4726741879823)⟩,⟨(44603081336272,44618629634764),(44659757168415,44675338447677)⟩⟩
private theorem minor310Cell22Weight50Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (424961417/5000000000 : ℝ)≤minorWeight p (47801/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47801/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((424961417/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight50Corner0.range
    (RatInterval.point (47801/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight50Corner1 : MinorBoxPowers := ⟨⟨(2374473321214,2378755423541),(2374473321214,2378755423541)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(7012556281102,7020912381798),(7012556281102,7020912381798)⟩,⟨(82371419795199,82411917120953),(82467585393184,82508152438156)⟩⟩
private theorem minor310Cell22Weight50Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (424961417/5000000000 : ℝ)≤minorWeight p (47801/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47801/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((424961417/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight50Corner1.range
    (RatInterval.point (47801/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight50Corner2 : MinorBoxPowers := ⟨⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(8258638387398,8263942395221),(8258638387398,8263942395221)⟩,⟨(73161563948639,73195510308755),(73217845519596,73251831124131)⟩⟩
private theorem minor310Cell22Weight50Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (424961417/5000000000 : ℝ)≤minorWeight p (76501/75000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (76501/75000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((424961417/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight50Corner2.range
    (RatInterval.point (76501/75000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight50Corner3 : MinorBoxPowers := ⟨⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(12274927838291,12283402268656),(12274927838291,12283402268656)⟩,⟨(117916084386888,117983922422787),(118011531617724,118079446835486)⟩⟩
private theorem minor310Cell22Weight50Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (424961417/5000000000 : ℝ)≤minorWeight p (76501/75000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (76501/75000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((424961417/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight50Corner3.range
    (RatInterval.point (76501/75000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight50 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47801/75000:ℚ), (76501/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (424961417/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight50Corner0Sound p hp) (minor310Cell22Weight50Corner1Sound p hp) (minor310Cell22Weight50Corner2Sound p hp) (minor310Cell22Weight50Corner3Sound p hp)


private def minor310Cell22Weight51Corner0 : MinorBoxPowers := ⟨⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(6505797743924,6515189705239),(6505797743924,6515189705239)⟩,⟨(37504499661559,37516057557894),(37530379257793,37541951165949)⟩⟩
private theorem minor310Cell22Weight51Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (608675881/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (76501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (76501/75000:ℚ))
  have h0 : (((608675881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (76501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight51Corner1 : MinorBoxPowers := ⟨⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(9676332467718,9677400889297),(9676332467718,9677400889297)⟩,⟨(73161563948639,73195510308755),(73217845519596,73251831124131)⟩⟩
private theorem minor310Cell22Weight51Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (608675881/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (76501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (76501/75000:ℚ))
  have h0 : (((608675881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (76501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight51Corner2 : MinorBoxPowers := ⟨⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(5623714047669,5627771863354),(5623714047669,5627771863354)⟩,⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(9676332467718,9677400889297),(9676332467718,9677400889297)⟩,⟨(73161563948639,73195510308755),(73217845519596,73251831124131)⟩⟩
private theorem minor310Cell22Weight51Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (608675881/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (76501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (76501/75000:ℚ))
  have h0 : (((608675881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (76501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight51Corner3 : MinorBoxPowers := ⟨⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(16272229096729,16282172583646),(16272229096729,16282172583646)⟩,⟨(10652105176159,10652949525268),(10652105176159,10652949525268)⟩,⟨(14374422266912,14391995218921),(14374422266912,14391995218921)⟩,⟨(117916084386888,117983922422787),(118011531617724,118079446835486)⟩⟩
private theorem minor310Cell22Weight51Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (608675881/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (76501/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (76501/75000:ℚ))
  have h0 : (((608675881/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (76501/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight51 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47801/75000:ℚ), (76501/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (608675881/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47801/75000:ℚ), (76501/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight51Corner0Sound p hp) (minor310Cell22Weight51Corner1Sound p hp) (minor310Cell22Weight51Corner2Sound p hp) (minor310Cell22Weight51Corner3Sound p hp)


private theorem minor310Cell22Weight52First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (19787/37500 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (19787/37500 : ℝ)
  have h2 : (⟨(19787/37500:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19787/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1302709592573/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10257702652047/2000000000000:ℚ), (51393829085653/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) (right:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10257702652047/2000000000000:ℚ), (26348269339113/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60930753753159/10000000000000:ℚ), (31407137052223/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(649691238679/5000000000000:ℚ), (1302709592573/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) (right:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(217672552607/400000000000:ℚ), (5460958612067/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13867448785273/2500000000000:ℚ), (57372460289271/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13867448785273/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight52Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((19787/37500 : ℝ)^p+(167/100 : ℝ)^p) (19787/37500 : ℝ) := by
  let v0 : ℝ := (19787/37500 : ℝ)
  have h0 : (⟨(19787/37500:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19787/37500:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(649691238679/5000000000000:ℚ), (1302709592573/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) (right:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10257702652047/2000000000000:ℚ), (51393829085653/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) (right:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52587895737593/10000000000000:ℚ), (26348269339113/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3123721006813/500000000000:ℚ), (31407137052223/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(217672552607/400000000000:ℚ), (5460958612067/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(57013461524193/10000000000000:ℚ), (57372460289271/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (57013461524193/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight52Data : MinorBoxPowers := ⟨⟨(1299382477358,1302709592573),(1299382477358,1302709592573)⟩,⟨(1299382477358,1302709592573),(1299382477358,1302709592573)⟩,⟨(51288513260235,51393829085653),(51288513260235,51393829085653)⟩,⟨(2178107284713,2189275808024),(2178107284713,2189275808024)⟩,⟨(171207429617609,171320817600975),(171807757746674,171921683590910)⟩⟩

private theorem minor310Cell22Weight52 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(127872711/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight52First p hp y hy)
  have boundY : minorWeight p (19787/37500 : ℝ) y (167/100 : ℝ)≤minorWeight p (19787/37500 : ℝ) (19787/37500 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (19787/37500 : ℝ) y,minorWeight_swap p (19787/37500 : ℝ) (19787/37500 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(19787/37500 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (19787/37500:ℚ)) (RatInterval.point_contains (19787/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell22Weight52Data.range (RatInterval.point (19787/37500:ℚ)) (RatInterval.point (19787/37500:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((127872711/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight53First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (19787/37500 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (19787/37500 : ℝ)
  have h2 : (⟨(19787/37500:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19787/37500:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10257702652047/2000000000000:ℚ), (74399514965869/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) (right:=powerIntervalFromScaled (233/100:ℚ) (148296423178761,148799029931738)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10257702652047/2000000000000:ℚ), (7439951496587/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60930753753159/10000000000000:ℚ), (35473688735727/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(649691238679/5000000000000:ℚ), (1302709592573/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) (right:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(217672552607/400000000000:ℚ), (5460958612067/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(13867448785273/2500000000000:ℚ), (8596331493173/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (13867448785273/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight53Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((19787/37500 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (19787/37500 : ℝ)
  have h0 : (⟨(19787/37500:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19787/37500:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(649691238679/5000000000000:ℚ), (1302709592573/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) (right:=powerIntervalFromScaled (19787/37500:ℚ) (1299382477358,1302709592573)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(649691238679/5000000000000:ℚ), (52108383703/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1543666383101/10000000000000:ℚ), (31056596687/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10257702652047/2000000000000:ℚ), (51393829085653/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) (right:=powerIntervalFromScaled (167/100:ℚ) (51288513260235,51393829085653)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(26849536691733/1250000000000:ℚ), (107721465763529/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-213899265143957/10000000000000:ℚ), (-106621731849757/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-106621731849757/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight53Data : MinorBoxPowers := ⟨⟨(1299382477358,1302709592573),(1299382477358,1302709592573)⟩,⟨(51288513260235,51393829085653),(51288513260235,51393829085653)⟩,⟨(0,2),(0,2)⟩,⟨(8600380530646,8604733154203),(8600380530646,8604733154203)⟩,⟨(164303497442958,164410735626599),(164876308234490,164984054122954)⟩⟩

private theorem minor310Cell22Weight53 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(523709677/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (19787/37500:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight53First p hp y hy)
  have boundY : minorWeight p (19787/37500 : ℝ) y (0 : ℝ)≤minorWeight p (19787/37500 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (19787/37500 : ℝ) y,minorWeight_swap p (19787/37500 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(19787/37500 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (19787/37500:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight53Data.range (RatInterval.point (19787/37500:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((523709677/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight54Corner0 : MinorBoxPowers := ⟨⟨(2528081076654,2532441256327),(2528081076654,2532441256327)⟩,⟨(2528081076654,2532441256327),(2528081076654,2532441256327)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(3580669227376,3593031033831),(3580669227376,3593031033831)⟩,⟨(197183502221359,197320590839865),(197873757142034,198011486939225)⟩⟩
private theorem minor310Cell22Weight54Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (180831389/10000000000 : ℝ)≤minorWeight p (48749/75000 : ℝ) (48749/75000 : ℝ) (126949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (48749/75000:ℚ))
    (RatInterval.point_contains (48749/75000:ℚ)) (RatInterval.point_contains (126949/75000:ℚ))
  have h0 : (((180831389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight54Corner0.range
    (RatInterval.point (48749/75000:ℚ)) (RatInterval.point (48749/75000:ℚ))
    (RatInterval.point (126949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight54Corner1 : MinorBoxPowers := ⟨⟨(2528081076654,2532441256327),(2528081076654,2532441256327)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(11201322283346,11205601731897),(11201322283346,11205601731897)⟩,⟨(566898619064414,567432409058670),(568906252292296,569442401911645)⟩⟩
private theorem minor310Cell22Weight54Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (180831389/10000000000 : ℝ)≤minorWeight p (48749/75000 : ℝ) (126949/75000 : ℝ) (126949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (48749/75000:ℚ))
    (RatInterval.point_contains (126949/75000:ℚ)) (RatInterval.point_contains (126949/75000:ℚ))
  have h0 : (((180831389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight54Corner1.range
    (RatInterval.point (48749/75000:ℚ)) (RatInterval.point (126949/75000:ℚ))
    (RatInterval.point (126949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight54Corner2 : MinorBoxPowers := ⟨⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(2528081076654,2532441256327),(2528081076654,2532441256327)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(11201322283346,11205601731897),(11201322283346,11205601731897)⟩,⟨(566898619064414,567432409058670),(568906252292296,569442401911645)⟩⟩
private theorem minor310Cell22Weight54Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (180831389/10000000000 : ℝ)≤minorWeight p (126949/75000 : ℝ) (48749/75000 : ℝ) (126949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (126949/75000:ℚ))
    (RatInterval.point_contains (48749/75000:ℚ)) (RatInterval.point_contains (126949/75000:ℚ))
  have h0 : (((180831389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight54Corner2.range
    (RatInterval.point (126949/75000:ℚ)) (RatInterval.point (48749/75000:ℚ))
    (RatInterval.point (126949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight54Corner3 : MinorBoxPowers := ⟨⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(53539566487552,53652396130644),(53539566487552,53652396130644)⟩,⟨(34920271969288,35067609488699),(34920271969288,35067609488699)⟩,⟨(1079847845596357,1081026992554613),(1083688151046491,1084872389187088)⟩⟩
private theorem minor310Cell22Weight54Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (180831389/10000000000 : ℝ)≤minorWeight p (126949/75000 : ℝ) (126949/75000 : ℝ) (126949/75000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (126949/75000:ℚ))
    (RatInterval.point_contains (126949/75000:ℚ)) (RatInterval.point_contains (126949/75000:ℚ))
  have h0 : (((180831389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight54Corner3.range
    (RatInterval.point (126949/75000:ℚ)) (RatInterval.point (126949/75000:ℚ))
    (RatInterval.point (126949/75000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight54 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(48749/75000:ℚ), (126949/75000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(48749/75000:ℚ), (126949/75000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(48749/75000:ℚ), (126949/75000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (180831389/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(48749/75000:ℚ), (126949/75000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight54Corner0Sound p hp) (minor310Cell22Weight54Corner1Sound p hp) (minor310Cell22Weight54Corner2Sound p hp) (minor310Cell22Weight54Corner3Sound p hp)


private def minor310Cell22Weight55Corner0 : MinorBoxPowers := ⟨⟨(2181895078327,2186061580312),(2181895078327,2186061580312)⟩,⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(4470586185560,4482680081359),(4470586185560,4482680081359)⟩,⟨(45126951237919,45142805023655),(45188019528025,45203909017490)⟩⟩
private theorem minor310Cell22Weight55Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (791166453/10000000000 : ℝ)≤minorWeight p (15517/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15517/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((791166453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight55Corner0.range
    (RatInterval.point (15517/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight55Corner1 : MinorBoxPowers := ⟨⟨(2181895078327,2186061580312),(2181895078327,2186061580312)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(6898929587765,6907528944580),(6898929587765,6907528944580)⟩,⟨(87047159029728,87091075975749),(87155473743527,87199470612733)⟩⟩
private theorem minor310Cell22Weight55Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (791166453/10000000000 : ℝ)≤minorWeight p (15517/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15517/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((791166453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight55Corner1.range
    (RatInterval.point (15517/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight55Corner2 : MinorBoxPowers := ⟨⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(8239761065978,8245116265219),(8239761065978,8245116265219)⟩,⟨(76706057457714,76742494742032),(76771979236518,76808463215434)⟩⟩
private theorem minor310Cell22Weight55Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (791166453/10000000000 : ℝ)≤minorWeight p (25917/25000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (25917/25000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((791166453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight55Corner2.range
    (RatInterval.point (25917/25000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight55Corner3 : MinorBoxPowers := ⟨⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(12705207201881,12715453646283),(12705207201881,12715453646283)⟩,⟨(126886773896860,126961942748952),(127000937534601,127076200657262)⟩⟩
private theorem minor310Cell22Weight55Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (791166453/10000000000 : ℝ)≤minorWeight p (25917/25000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (25917/25000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((791166453/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight55Corner3.range
    (RatInterval.point (25917/25000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight55 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15517/25000:ℚ), (25917/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (791166453/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight55Corner0Sound p hp) (minor310Cell22Weight55Corner1Sound p hp) (minor310Cell22Weight55Corner2Sound p hp) (minor310Cell22Weight55Corner3Sound p hp)


private def minor310Cell22Weight56Corner0 : MinorBoxPowers := ⟨⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(6230633762018,6240533419278),(6230633762018,6240533419278)⟩,⟨(37309841489555,37321294127062),(37338797159373,37350265439309)⟩⟩
private theorem minor310Cell22Weight56Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (291519383/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (25917/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (25917/25000:ℚ))
  have h0 : (((291519383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (25917/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight56Corner1 : MinorBoxPowers := ⟨⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(9615003900418,9616270722182),(9615003900418,9616270722182)⟩,⟨(76706057457714,76742494742032),(76771979236518,76808463215434)⟩⟩
private theorem minor310Cell22Weight56Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (291519383/2500000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (25917/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (25917/25000:ℚ))
  have h0 : (((291519383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (25917/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight56Corner2 : MinorBoxPowers := ⟨⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(5307546610627,5311761433709),(5307546610627,5311761433709)⟩,⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(9615003900418,9616270722182),(9615003900418,9616270722182)⟩,⟨(76706057457714,76742494742032),(76771979236518,76808463215434)⟩⟩
private theorem minor310Cell22Weight56Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (291519383/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (25917/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (25917/25000:ℚ))
  have h0 : (((291519383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (25917/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight56Corner3 : MinorBoxPowers := ⟨⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(16949615053498,16960840393074),(16949615053498,16960840393074)⟩,⟨(11216965071505,11218581476317),(11216965071505,11218581476317)⟩,⟨(14818070249670,14837704082149),(14818070249670,14837704082149)⟩,⟨(126886773896860,126961942748952),(127000937534601,127076200657262)⟩⟩
private theorem minor310Cell22Weight56Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (291519383/2500000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (25917/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (25917/25000:ℚ))
  have h0 : (((291519383/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (25917/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight56 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15517/25000:ℚ), (25917/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (291519383/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15517/25000:ℚ), (25917/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight56Corner0Sound p hp) (minor310Cell22Weight56Corner1Sound p hp) (minor310Cell22Weight56Corner2Sound p hp) (minor310Cell22Weight56Corner3Sound p hp)


private theorem minor310Cell22Weight57First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (13983/25000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (13983/25000 : ℝ)
  have h2 : (⟨(13983/25000:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13983/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (392176170311/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4840856263239/1000000000000:ℚ), (9700889521001/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) (right:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4840856263239/1000000000000:ℚ), (50073152286249/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57509372407279/10000000000000:ℚ), (59687197525209/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(782531517357/5000000000000:ℚ), (392176170311/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) (right:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3277241994691/5000000000000:ℚ), (263040400951/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3183335148969/625000000000:ℚ), (53132713535827/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3183335148969/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight57Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13983/25000 : ℝ)^p+(41/25 : ℝ)^p) (13983/25000 : ℝ) := by
  let v0 : ℝ := (13983/25000 : ℝ)
  have h0 : (⟨(13983/25000:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13983/25000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(782531517357/5000000000000:ℚ), (392176170311/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) (right:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(4840856263239/1000000000000:ℚ), (9700889521001/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) (right:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1561675802097/312500000000:ℚ), (50073152286249/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59368667292519/10000000000000:ℚ), (59687197525209/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3277241994691/5000000000000:ℚ), (263040400951/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6599082158593/1250000000000:ℚ), (53132713535827/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6599082158593/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell22Weight57Data : MinorBoxPowers := ⟨⟨(1565063034714,1568704681244),(1565063034714,1568704681244)⟩,⟨(1565063034714,1568704681244),(1565063034714,1568704681244)⟩,⟨(48408562632390,48504447605005),(48408562632390,48504447605005)⟩,⟨(2502777672645,2514438334337),(2502777672645,2514438334337)⟩,⟨(158813486540164,158915882581740),(159349948902136,159452816171232)⟩⟩

private theorem minor310Cell22Weight57 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(316653/20000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight57First p hp y hy)
  have boundY : minorWeight p (13983/25000 : ℝ) y (41/25 : ℝ)≤minorWeight p (13983/25000 : ℝ) (13983/25000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (13983/25000 : ℝ) y,minorWeight_swap p (13983/25000 : ℝ) (13983/25000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13983/25000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell22Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (13983/25000:ℚ)) (RatInterval.point_contains (13983/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell22Weight57Data.range (RatInterval.point (13983/25000:ℚ)) (RatInterval.point (13983/25000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((316653/20000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell22Weight58First (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (13983/25000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (13983/25000 : ℝ)
  have h2 : (⟨(13983/25000:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13983/25000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4840856263239/1000000000000:ℚ), (155001218931391/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) (right:=powerIntervalFromScaled (59/25:ℚ) (154469757754078,155001218931391)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4840856263239/1000000000000:ℚ), (155001218931393/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57509372407279/10000000000000:ℚ), (184761452966221/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(782531517357/5000000000000:ℚ), (392176170311/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) (right:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3277241994691/5000000000000:ℚ), (263040400951/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3183335148969/625000000000:ℚ), (178206968976839/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3183335148969/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell22Weight58Second (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13983/25000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (13983/25000 : ℝ)
  have h0 : (⟨(13983/25000:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13983/25000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(297/250:ℚ), (149/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1047/250:ℚ), (524/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(782531517357/5000000000000:ℚ), (392176170311/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) (right:=powerIntervalFromScaled (13983/25000:ℚ) (1565063034714,1568704681244)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(782531517357/5000000000000:ℚ), (784352340623/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(46482372131/250000000000:ℚ), (934947990023/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(4840856263239/1000000000000:ℚ), (9700889521001/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) (right:=powerIntervalFromScaled (41/25:ℚ) (48408562632390,48504447605005)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(202735060304449/10000000000000:ℚ), (203330644360181/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-201471349474941/10000000000000:ℚ), (-200865164324403/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-200865164324403/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell22Weight58Data : MinorBoxPowers := ⟨⟨(1565063034714,1568704681244),(1565063034714,1568704681244)⟩,⟨(48408562632390,48504447605005),(48408562632390,48504447605005)⟩,⟨(0,2),(0,2)⟩,⟨(9022045289249,9025161582618),(9022045289249,9025161582618)⟩,⟨(150765954305461,150861332971123),(151272640731312,151368458321198)⟩⟩

private theorem minor310Cell22Weight58 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(299310333/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (13983/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell22Weight58First p hp y hy)
  have boundY : minorWeight p (13983/25000 : ℝ) y (0 : ℝ)≤minorWeight p (13983/25000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (13983/25000 : ℝ) y,minorWeight_swap p (13983/25000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(13983/25000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell22Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell22Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (13983/25000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell22Weight58Data.range (RatInterval.point (13983/25000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((299310333/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell22Weight59Corner0 : MinorBoxPowers := ⟨⟨(1993004731875,1997037127002),(1993004731875,1997037127002)⟩,⟨(1993004731875,1997037127002),(1993004731875,1997037127002)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(2997959559068,3010103220301),(2997959559068,3010103220301)⟩,⟨(219100486640269,219258199241559),(219915455735853,220073945424345)⟩⟩
private theorem minor310Cell22Weight59Corner0Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (136225101/10000000000 : ℝ)≤minorWeight p (15083/25000 : ℝ) (15083/25000 : ℝ) (43483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (15083/25000:ℚ))
    (RatInterval.point_contains (15083/25000:ℚ)) (RatInterval.point_contains (43483/25000:ℚ))
  have h0 : (((136225101/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight59Corner0.range
    (RatInterval.point (15083/25000:ℚ)) (RatInterval.point (15083/25000:ℚ))
    (RatInterval.point (43483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight59Corner1 : MinorBoxPowers := ⟨⟨(1993004731875,1997037127002),(1993004731875,1997037127002)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(10589160459200,10591201682251),(10589160459200,10591201682251)⟩,⟨(649094098417458,649725788943453),(651518455725573,652153072323974)⟩⟩
private theorem minor310Cell22Weight59Corner1Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (136225101/10000000000 : ℝ)≤minorWeight p (15083/25000 : ℝ) (43483/25000 : ℝ) (43483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (15083/25000:ℚ))
    (RatInterval.point_contains (43483/25000:ℚ)) (RatInterval.point_contains (43483/25000:ℚ))
  have h0 : (((136225101/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight59Corner1.range
    (RatInterval.point (15083/25000:ℚ)) (RatInterval.point (43483/25000:ℚ))
    (RatInterval.point (43483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight59Corner2 : MinorBoxPowers := ⟨⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(1993004731875,1997037127002),(1993004731875,1997037127002)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(10589160459200,10591201682251),(10589160459200,10591201682251)⟩,⟨(649094098417458,649725788943453),(651518455725573,652153072323974)⟩⟩
private theorem minor310Cell22Weight59Corner2Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (136225101/10000000000 : ℝ)≤minorWeight p (43483/25000 : ℝ) (15083/25000 : ℝ) (43483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43483/25000:ℚ))
    (RatInterval.point_contains (15083/25000:ℚ)) (RatInterval.point_contains (43483/25000:ℚ))
  have h0 : (((136225101/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight59Corner2.range
    (RatInterval.point (43483/25000:ℚ)) (RatInterval.point (15083/25000:ℚ))
    (RatInterval.point (43483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell22Weight59Corner3 : MinorBoxPowers := ⟨⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(58388835895706,58518250639057),(58388835895706,58518250639057)⟩,⟨(37251320311724,37416633167961),(37251320311724,37416633167961)⟩,⟨(1249859020498384,1251266456396811),(1254534068072953,1255947861436871)⟩⟩
private theorem minor310Cell22Weight59Corner3Sound (p : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p) :
    (136225101/10000000000 : ℝ)≤minorWeight p (43483/25000 : ℝ) (43483/25000 : ℝ) (43483/25000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell22Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43483/25000:ℚ))
    (RatInterval.point_contains (43483/25000:ℚ)) (RatInterval.point_contains (43483/25000:ℚ))
  have h0 : (((136225101/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell22Weight59Corner3.range
    (RatInterval.point (43483/25000:ℚ)) (RatInterval.point (43483/25000:ℚ))
    (RatInterval.point (43483/25000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell22Weight59 (p x y z : ℝ) (hp : (⟨(797/250:ℚ), (399/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(15083/25000:ℚ), (43483/25000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(15083/25000:ℚ), (43483/25000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(15083/25000:ℚ), (43483/25000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (136225101/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(797/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(15083/25000:ℚ), (43483/25000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell22Weight59Corner0Sound p hp) (minor310Cell22Weight59Corner1Sound p hp) (minor310Cell22Weight59Corner2Sound p hp) (minor310Cell22Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((60301/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64001/75000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1256027/8000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((60301/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64001/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1939277003/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((4937/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1978/9375 : ℚ) : ℝ))) (hy : (((4937/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1978/9375 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3229799/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((4937/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1978/9375 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((4937/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1978/9375 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(4937/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11486373/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((83749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((91949/75000 : ℚ) : ℝ))) (hy : (((83749/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((91949/75000 : ℚ) : ℝ))) (hz : (((83749/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((91949/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (849310397/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((59051/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65251/75000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1491527153/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((59051/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65251/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (230644873/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((7499/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18199/75000 : ℚ) : ℝ))) (hy : (((7499/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18199/75000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9762921/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((7499/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18199/75000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((7499/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18199/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(7499/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(23123833/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((80249/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((95449/75000 : ℚ) : ℝ))) (hy : (((80249/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((95449/75000 : ℚ) : ℝ))) (hz : (((80249/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((95449/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (759038017/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((19267/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22167/25000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1413283253/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((19267/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22167/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (439237253/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((427/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3429/12500 : ℚ) : ℝ))) (hy : (((427/6250 : ℚ) : ℝ) ≤ y ∧ y ≤ ((3429/12500 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14173371/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((427/6250 : ℚ) : ℝ) ≤ x ∧ x ≤ ((3429/12500 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((427/6250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((3429/12500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(427/6250 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(71307843/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((25583/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32983/25000 : ℚ) : ℝ))) (hy : (((25583/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((32983/25000 : ℚ) : ℝ))) (hz : (((25583/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32983/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1064237/15625000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((56551/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((67751/75000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (13358747/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((56551/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((67751/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (104637289/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((2749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22949/75000 : ℚ) : ℝ))) (hy : (((2749/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22949/75000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4984737/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((2749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22949/75000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((2749/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22949/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2749/75000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(86612069/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((73249/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((102449/75000 : ℚ) : ℝ))) (hy : (((73249/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((102449/75000 : ℚ) : ℝ))) (hz : (((73249/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((102449/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (76686449/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((55301/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((69001/75000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (314949257/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((55301/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((69001/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (798245727/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((187/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6331/18750 : ℚ) : ℝ))) (hy : (((187/37500 : ℚ) : ℝ) ≤ y ∧ y ≤ ((6331/18750 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27347653/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((187/37500 : ℚ) : ℝ) ≤ x ∧ x ≤ ((6331/18750 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((187/37500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((6331/18750 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(187/37500 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(207823863/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((69749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((105949/75000 : ℚ) : ℝ))) (hy : (((69749/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((105949/75000 : ℚ) : ℝ))) (hz : (((69749/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((105949/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (271390189/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((18017/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23417/25000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (296367423/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((18017/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23417/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (761729593/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9233/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((9233/25000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(143479/39062500 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((9233/25000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((9233/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(30853421/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((22083/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36483/25000 : ℚ) : ℝ))) (hy : (((22083/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36483/25000 : ℚ) : ℝ))) (hz : (((22083/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36483/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (466816509/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((52801/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71501/75000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (556619513/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((52801/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((71501/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1454757949/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15037/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((15037/37500 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(48463933/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((15037/37500 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((15037/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(58134513/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((62749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((112949/75000 : ℚ) : ℝ))) (hy : (((62749/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((112949/75000 : ℚ) : ℝ))) (hz : (((62749/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((112949/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (199054631/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((51551/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72751/75000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (260845663/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((51551/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72751/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1390075121/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32449/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((32449/75000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(31484109/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((32449/75000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32449/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(339817229/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((59249/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((116449/75000 : ℚ) : ℝ))) (hy : (((59249/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((116449/75000 : ℚ) : ℝ))) (hz : (((59249/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((116449/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (168504223/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((16767/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((24667/25000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (976114907/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((16767/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((24667/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (53164979/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1451/3125 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((1451/3125 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(80705069/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((1451/3125 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1451/3125 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(78946107/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((18583/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((39983/25000 : ℚ) : ℝ))) (hy : (((18583/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((39983/25000 : ℚ) : ℝ))) (hz : (((18583/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((39983/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (283388693/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((49051/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((75251/75000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (455796447/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((49051/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((75251/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (317909161/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37199/75000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((37199/75000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(102168887/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((37199/75000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((37199/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(22793971/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((52249/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((123449/75000 : ℚ) : ℝ))) (hy : (((52249/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((123449/75000 : ℚ) : ℝ))) (hz : (((52249/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((123449/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (235395149/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((47801/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76501/75000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (424961417/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((47801/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((76501/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (608675881/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19787/37500 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((19787/37500 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(127872711/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((19787/37500 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((19787/37500 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(523709677/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((48749/75000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((126949/75000 : ℚ) : ℝ))) (hy : (((48749/75000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((126949/75000 : ℚ) : ℝ))) (hz : (((48749/75000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((126949/75000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (180831389/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((15517/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((25917/25000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (791166453/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((15517/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((25917/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (291519383/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13983/25000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13983/25000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(316653/20000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13983/25000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13983/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(299310333/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((797/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((399/125 : ℚ) : ℝ)))
    (hx : (((15083/25000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43483/25000 : ℚ) : ℝ))) (hy : (((15083/25000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43483/25000 : ℚ) : ℝ))) (hz : (((15083/25000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43483/25000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (136225101/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell22Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell22Weight59⟩

#print axioms solution
