-- Prove2me | solution 1 for Hlawka310.movingContactCell17Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:09:10.165434+00:00
-- url     : https://prove2.me/submissions/e82c2909-9646-4ab4-b740-ca6f9e71d141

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

private def minor310Cell17Weight0Corner0 : MinorBoxPowers := ⟨⟨(5085675167700,5090013355358),(5085675167700,5090013355358)⟩,⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(7652583471312,7659574327757),(7652583471312,7659574327757)⟩,⟨(47119851078230,47137115688103),(47137365590702,47154640759269)⟩⟩
private theorem minor310Cell17Weight0Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (315775271/2000000000 : ℝ)≤minorWeight p (242407/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (242407/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((315775271/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight0Corner0.range
    (RatInterval.point (242407/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight0Corner1 : MinorBoxPowers := ⟨⟨(5085675167700,5090013355358),(5085675167700,5090013355358)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(7926455299032,7932744287472),(7926455299032,7932744287472)⟩,⟨(50165884799814,50185008385026),(50184006649120,50203141427573)⟩⟩
private theorem minor310Cell17Weight0Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (315775271/2000000000 : ℝ)≤minorWeight p (242407/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (242407/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((315775271/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight0Corner1.range
    (RatInterval.point (242407/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight0Corner2 : MinorBoxPowers := ⟨⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(8202997408959,8208544999290),(8202997408959,8208544999290)⟩,⟨(50492975524033,50512301379543),(50509171571871,50528507455934)⟩⟩
private theorem minor310Cell17Weight0Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (315775271/2000000000 : ℝ)≤minorWeight p (257207/300000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (257207/300000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((315775271/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight0Corner2.range
    (RatInterval.point (257207/300000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight0Corner3 : MinorBoxPowers := ⟨⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(8496567534865,8501293370259),(8496567534865,8501293370259)⟩,⟨(53624189173830,53645476248655),(53640946164307,53662243853416)⟩⟩
private theorem minor310Cell17Weight0Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (315775271/2000000000 : ℝ)≤minorWeight p (257207/300000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (257207/300000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((315775271/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight0Corner3.range
    (RatInterval.point (257207/300000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight0 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(242407/300000:ℚ), (257207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (315775271/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight0Corner0Sound p hp) (minor310Cell17Weight0Corner1Sound p hp) (minor310Cell17Weight0Corner2Sound p hp) (minor310Cell17Weight0Corner3Sound p hp)


private def minor310Cell17Weight1Corner0 : MinorBoxPowers := ⟨⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(9651938017027,9653105094747),(9651938017027,9653105094747)⟩,⟨(47438738081087,47456195173856),(47454376338624,47471842883844)⟩⟩
private theorem minor310Cell17Weight1Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (241182537/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (257207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (257207/300000:ℚ))
  have h0 : (((241182537/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (257207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight1Corner1 : MinorBoxPowers := ⟨⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(9997363051028,9997372049674),(9997363051028,9997372049674)⟩,⟨(50492975524033,50512301379543),(50509171571871,50528507455934)⟩⟩
private theorem minor310Cell17Weight1Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (241182537/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (257207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (257207/300000:ℚ))
  have h0 : (((241182537/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (257207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight1Corner2 : MinorBoxPowers := ⟨⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(9531905391785,9532481656269),(9531905391785,9532481656269)⟩,⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(9997363051028,9997372049674),(9997363051028,9997372049674)⟩,⟨(50492975524033,50512301379543),(50509171571871,50528507455934)⟩⟩
private theorem minor310Cell17Weight1Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (241182537/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (257207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (257207/300000:ℚ))
  have h0 : (((241182537/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (257207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight1Corner3 : MinorBoxPowers := ⟨⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(10482971904588,10483596230807),(10482971904588,10483596230807)⟩,⟨(6137455703185,6141235115205),(6137455703185,6141235115205)⟩,⟨(10353916891878,10355150208980),(10353916891878,10355150208980)⟩,⟨(53624189173830,53645476248655),(53640946164307,53662243853416)⟩⟩
private theorem minor310Cell17Weight1Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (241182537/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (257207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (257207/300000:ℚ))
  have h0 : (((241182537/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (257207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight1 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(242407/300000:ℚ), (257207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (241182537/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(242407/300000:ℚ), (257207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight1Corner0Sound p hp) (minor310Cell17Weight1Corner1Sound p hp) (minor310Cell17Weight1Corner2Sound p hp) (minor310Cell17Weight1Corner3Sound p hp)


private theorem minor310Cell17Weight2First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (62093/300000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (62093/300000 : ℝ)
  have h2 : (⟨(62093/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7297869531/5000000000000:ℚ), (68051696819/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38293/300000:ℚ) (14595739062,14716417433)) (right:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(42838968865871/5000000000000:ℚ), (85910623188827/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) (right:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21423133367701/2500000000000:ℚ), (42989337442823/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(100088879093899/10000000000000:ℚ), (50383503482989/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(33812139209/5000000000000:ℚ), (68051696819/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) (right:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(140928996223/5000000000000:ℚ), (283911679129/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9980496741477/1000000000000:ℚ), (25121287243383/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9980496741477/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight2Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((62093/300000 : ℝ)^p+(197/100 : ℝ)^p) (62093/300000 : ℝ) := by
  let v0 : ℝ := (62093/300000 : ℝ)
  have h0 : (⟨(62093/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62093/300000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(33812139209/5000000000000:ℚ), (68051696819/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) (right:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(42838968865871/5000000000000:ℚ), (85910623188827/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) (right:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1071819525127/125000000000:ℚ), (42989337442823/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(50075408213933/5000000000000:ℚ), (50383503482989/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(140928996223/5000000000000:ℚ), (283911679129/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(99866904748737/10000000000000:ℚ), (25121287243383/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (99866904748737/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight2Data : MinorBoxPowers := ⟨⟨(67624278418,68051696819),(67624278418,68051696819)⟩,⟨(67624278418,68051696819),(67624278418,68051696819)⟩,⟨(85677937731742,85910623188827),(85677937731742,85910623188827)⟩,⟨(249183759827,252343639974),(249183759827,252343639974)⟩,⟨(373616112631244,373935934530876),(375330338953569,375652034652320)⟩⟩

private theorem minor310Cell17Weight2 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6754089/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight2First p hp y hy)
  have boundY : minorWeight p (62093/300000 : ℝ) y (197/100 : ℝ)≤minorWeight p (62093/300000 : ℝ) (62093/300000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (62093/300000 : ℝ) y,minorWeight_swap p (62093/300000 : ℝ) (62093/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(62093/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (62093/300000:ℚ)) (RatInterval.point_contains (62093/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell17Weight2Data.range (RatInterval.point (62093/300000:ℚ)) (RatInterval.point (62093/300000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6754089/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight3First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(38293/300000 : ℝ)^p) (62093/300000 : ℝ) := by
  let v0 : ℝ := (38293/300000 : ℝ)
  have h0 : (⟨(38293/300000:ℚ), (38293/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38293/300000:ℚ)
  let v2 : ℝ := (62093/300000 : ℝ)
  have h2 : (⟨(62093/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(42838968865871/5000000000000:ℚ), (4724408438971/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) (right:=powerIntervalFromScaled (203/100:ℚ) (94220943346315,94488168779420)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7297869531/5000000000000:ℚ), (14716417433/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38293/300000:ℚ) (14595739062,14716417433)) (right:=powerIntervalFromScaled (38293/300000:ℚ) (14595739062,14716417433)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21423133367701/2500000000000:ℚ), (94502885196853/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(100088879093899/10000000000000:ℚ), (13844672681339/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(33812139209/5000000000000:ℚ), (68051696819/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) (right:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(140928996223/5000000000000:ℚ), (283911679129/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9980496741477/1000000000000:ℚ), (55237761729133/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9980496741477/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight3Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((62093/300000 : ℝ)^p+(38293/300000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (62093/300000 : ℝ)
  have h0 : (⟨(62093/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62093/300000:ℚ)
  let v2 : ℝ := (38293/300000 : ℝ)
  have h2 : (⟨(38293/300000:ℚ), (38293/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (38293/300000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(33812139209/5000000000000:ℚ), (68051696819/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) (right:=powerIntervalFromScaled (62093/300000:ℚ) (67624278418,68051696819)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(7297869531/5000000000000:ℚ), (14716417433/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (38293/300000:ℚ) (14595739062,14716417433)) (right:=powerIntervalFromScaled (38293/300000:ℚ) (14595739062,14716417433)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(2055500437/250000000000:ℚ), (20692028563/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1500515319/156250000000:ℚ), (6062764369/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(42838968865871/5000000000000:ℚ), (85910623188827/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) (right:=powerIntervalFromScaled (197/100:ℚ) (85677937731742,85910623188827)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(3571056444659/100000000000:ℚ), (358419119943787/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-358323086963371/10000000000000:ℚ), (-89252160058999/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-89252160058999/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight3Data : MinorBoxPowers := ⟨⟨(67624278418,68051696819),(67624278418,68051696819)⟩,⟨(85677937731742,85910623188827),(85677937731742,85910623188827)⟩,⟨(14595739062,14716417433),(14595739062,14716417433)⟩,⟨(3494413417686,3506975515667),(3494413417686,3506975515667)⟩,⟨(373227318199096,373546715371022),(374938567837486,375259835132590)⟩⟩

private theorem minor310Cell17Weight3 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(38293/300000 : ℝ)^p) : minorWeight p x y z≤(93963527/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(38293/300000:ℚ), (62093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(38293/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight3First p hp y hy)
  have boundY : minorWeight p (62093/300000 : ℝ) y (38293/300000 : ℝ)≤minorWeight p (62093/300000 : ℝ) (197/100 : ℝ) (38293/300000 : ℝ) := by
    rw [minorWeight_swap p (62093/300000 : ℝ) y,minorWeight_swap p (62093/300000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(62093/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (62093/300000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (38293/300000:ℚ))
  have exactUpper : ((minor310Cell17Weight3Data.range (RatInterval.point (62093/300000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (38293/300000:ℚ))).hi:ℝ)≤
      (((93963527/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight4Corner0 : MinorBoxPowers := ⟨⟨(14023477216706,14029465878437),(14023477216706,14029465878437)⟩,⟨(14023477216706,14029465878437),(14023477216706,14029465878437)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(12831798941710,12842760803777),(12831798941710,12842760803777)⟩,⟨(135138585885629,135221765624028),(135270162908185,135353454763448)⟩⟩
private theorem minor310Cell17Weight4Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (53724057/625000000 : ℝ)≤minorWeight p (333793/300000 : ℝ) (333793/300000 : ℝ) (366593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (333793/300000:ℚ))
    (RatInterval.point_contains (333793/300000:ℚ)) (RatInterval.point_contains (366593/300000:ℚ))
  have h0 : (((53724057/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight4Corner0.range
    (RatInterval.point (333793/300000:ℚ)) (RatInterval.point (333793/300000:ℚ))
    (RatInterval.point (366593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight4Corner1 : MinorBoxPowers := ⟨⟨(14023477216706,14029465878437),(14023477216706,14029465878437)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(14316381265148,14333984525101),(14316381265148,14333984525101)⟩,⟨(159482856412753,159587267153803),(159671092192097,159775670708287)⟩⟩
private theorem minor310Cell17Weight4Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (53724057/625000000 : ℝ)≤minorWeight p (333793/300000 : ℝ) (366593/300000 : ℝ) (366593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (333793/300000:ℚ))
    (RatInterval.point_contains (366593/300000:ℚ)) (RatInterval.point_contains (366593/300000:ℚ))
  have h0 : (((53724057/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight4Corner1.range
    (RatInterval.point (333793/300000:ℚ)) (RatInterval.point (366593/300000:ℚ))
    (RatInterval.point (366593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight4Corner2 : MinorBoxPowers := ⟨⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(14023477216706,14029465878437),(14023477216706,14029465878437)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(14316381265148,14333984525101),(14316381265148,14333984525101)⟩,⟨(159482856412753,159587267153803),(159671092192097,159775670708287)⟩⟩
private theorem minor310Cell17Weight4Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (53724057/625000000 : ℝ)≤minorWeight p (366593/300000 : ℝ) (333793/300000 : ℝ) (366593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (366593/300000:ℚ))
    (RatInterval.point_contains (333793/300000:ℚ)) (RatInterval.point_contains (366593/300000:ℚ))
  have h0 : (((53724057/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight4Corner2.range
    (RatInterval.point (366593/300000:ℚ)) (RatInterval.point (333793/300000:ℚ))
    (RatInterval.point (366593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight4Corner3 : MinorBoxPowers := ⟨⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(18871886205331,18887025244823),(18871886205331,18887025244823)⟩,⟨(15972723190266,15998360127164),(15972723190266,15998360127164)⟩,⟨(185440144843481,185568162342141),(185690776890856,185819026723591)⟩⟩
private theorem minor310Cell17Weight4Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (53724057/625000000 : ℝ)≤minorWeight p (366593/300000 : ℝ) (366593/300000 : ℝ) (366593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (366593/300000:ℚ))
    (RatInterval.point_contains (366593/300000:ℚ)) (RatInterval.point_contains (366593/300000:ℚ))
  have h0 : (((53724057/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight4Corner3.range
    (RatInterval.point (366593/300000:ℚ)) (RatInterval.point (366593/300000:ℚ))
    (RatInterval.point (366593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight4 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(333793/300000:ℚ), (366593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(333793/300000:ℚ), (366593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(333793/300000:ℚ), (366593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (53724057/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(333793/300000:ℚ), (366593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight4Corner0Sound p hp) (minor310Cell17Weight4Corner1Sound p hp) (minor310Cell17Weight4Corner2Sound p hp) (minor310Cell17Weight4Corner3Sound p hp)


private def minor310Cell17Weight5Corner0 : MinorBoxPowers := ⟨⟨(4760327428481,4764785304874),(4760327428481,4764785304874)⟩,⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(7334808296695,7342571623503),(7334808296695,7342571623503)⟩,⟨(46239413571173,46256149401712),(46260948971430,46277697688859)⟩⟩
private theorem minor310Cell17Weight5Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (750766661/5000000000 : ℝ)≤minorWeight p (237407/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (237407/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((750766661/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight5Corner0.range
    (RatInterval.point (237407/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight5Corner1 : MinorBoxPowers := ⟨⟨(4760327428481,4764785304874),(4760327428481,4764785304874)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(7869325733608,7875763828091),(7869325733608,7875763828091)⟩,⟨(52364804743990,52385297665532),(52388091143806,52408598685014)⟩⟩
private theorem minor310Cell17Weight5Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (750766661/5000000000 : ℝ)≤minorWeight p (237407/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (237407/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((750766661/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight5Corner1.range
    (RatInterval.point (237407/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight5Corner2 : MinorBoxPowers := ⟨⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(8240649831003,8246093998085),(8240649831003,8246093998085)⟩,⟨(51906860181969,51927066095774),(51926328885965,51946546982011)⟩⟩
private theorem minor310Cell17Weight5Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (750766661/5000000000 : ℝ)≤minorWeight p (262207/300000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (262207/300000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((750766661/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight5Corner2.range
    (RatInterval.point (262207/300000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight5Corner3 : MinorBoxPowers := ⟨⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(8841179640099,8844896878537),(8841179640099,8844896878537)⟩,⟨(58316135808486,58340441886398),(58337210528095,58361530373393)⟩⟩
private theorem minor310Cell17Weight5Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (750766661/5000000000 : ℝ)≤minorWeight p (262207/300000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (262207/300000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((750766661/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight5Corner3.range
    (RatInterval.point (262207/300000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight5 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(237407/300000:ℚ), (262207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (750766661/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight5Corner0Sound p hp) (minor310Cell17Weight5Corner1Sound p hp) (minor310Cell17Weight5Corner2Sound p hp) (minor310Cell17Weight5Corner3Sound p hp)


private def minor310Cell17Weight6Corner0 : MinorBoxPowers := ⟨⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(9310927502446,9313196606680),(9310927502446,9313196606680)⟩,⟨(45804099795666,45820575642323),(45822002878318,45838489398066)⟩⟩
private theorem minor310Cell17Weight6Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (458987749/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (262207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (262207/300000:ℚ))
  have h0 : (((458987749/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (262207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight6Corner1 : MinorBoxPowers := ⟨⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(9989452816617,9989488794907),(9989452816617,9989488794907)⟩,⟨(51906860181969,51927066095774),(51926328885965,51946546982011)⟩⟩
private theorem minor310Cell17Weight6Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (458987749/2500000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (262207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (262207/300000:ℚ))
  have h0 : (((458987749/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (262207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight6Corner2 : MinorBoxPowers := ⟨⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(9079040242419,9080146471292),(9079040242419,9080146471292)⟩,⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(9989452816617,9989488794907),(9989452816617,9989488794907)⟩,⟨(51906860181969,51927066095774),(51926328885965,51946546982011)⟩⟩
private theorem minor310Cell17Weight6Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (458987749/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (262207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (262207/300000:ℚ))
  have h0 : (((458987749/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (262207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight6Corner3 : MinorBoxPowers := ⟨⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(10981668454454,10982966951084),(10981668454454,10982966951084)⟩,⟨(6523956271082,6527470973542),(6523956271082,6527470973542)⟩,⟨(10714890987265,10717425041621),(10714890987265,10717425041621)⟩,⟨(58316135808486,58340441886398),(58337210528095,58361530373393)⟩⟩
private theorem minor310Cell17Weight6Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (458987749/2500000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (262207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (262207/300000:ℚ))
  have h0 : (((458987749/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (262207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight6 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(237407/300000:ℚ), (262207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (458987749/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(237407/300000:ℚ), (262207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight6Corner0Sound p hp) (minor310Cell17Weight6Corner1Sound p hp) (minor310Cell17Weight6Corner2Sound p hp) (minor310Cell17Weight6Corner3Sound p hp)


private theorem minor310Cell17Weight7First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (71593/300000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (71593/300000 : ℝ)
  have h2 : (⟨(71593/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(590785029/1000000000000:ℚ), (106834077227/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28793/300000:ℚ) (5907850290,5963494444)) (right:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(81612349440063/10000000000000:ℚ), (8182897050729/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) (right:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81618257290353/10000000000000:ℚ), (81935804584517/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23832531128783/2500000000000:ℚ), (48014381486527/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53111773643/5000000000000:ℚ), (106834077227/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) (right:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6917808517/156250000000:ℚ), (27856985637/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4744220637247/500000000000:ℚ), (47793011613983/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4744220637247/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight7Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((71593/300000 : ℝ)^p+(97/50 : ℝ)^p) (71593/300000 : ℝ) := by
  let v0 : ℝ := (71593/300000 : ℝ)
  have h0 : (⟨(71593/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71593/300000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(53111773643/5000000000000:ℚ), (106834077227/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) (right:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(81612349440063/10000000000000:ℚ), (8182897050729/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) (right:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81718572987349/10000000000000:ℚ), (81935804584517/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(95447293249223/10000000000000:ℚ), (48014381486527/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6917808517/156250000000:ℚ), (27856985637/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(95001581479031/10000000000000:ℚ), (47793011613983/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (95001581479031/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight7Data : MinorBoxPowers := ⟨⟨(106223547286,106834077227),(106223547286,106834077227)⟩,⟨(106223547286,106834077227),(106223547286,106834077227)⟩,⟨(81612349440063,81828970507290),(81612349440063,81828970507290)⟩,⟨(347891945994,351902522636),(347891945994,351902522636)⟩,⟨(344835322108943,345123968953644),(346383050195168,346673359471227)⟩⟩

private theorem minor310Cell17Weight7 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(2040989/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight7First p hp y hy)
  have boundY : minorWeight p (71593/300000 : ℝ) y (97/50 : ℝ)≤minorWeight p (71593/300000 : ℝ) (71593/300000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (71593/300000 : ℝ) y,minorWeight_swap p (71593/300000 : ℝ) (71593/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(71593/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (71593/300000:ℚ)) (RatInterval.point_contains (71593/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell17Weight7Data.range (RatInterval.point (71593/300000:ℚ)) (RatInterval.point (71593/300000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((2040989/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight8First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(28793/300000 : ℝ)^p) (71593/300000 : ℝ) := by
  let v0 : ℝ := (28793/300000 : ℝ)
  have h0 : (⟨(28793/300000:ℚ), (28793/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28793/300000:ℚ)
  let v2 : ℝ := (71593/300000 : ℝ)
  have h2 : (⟨(71593/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(81612349440063/10000000000000:ℚ), (154670271913/15625000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) (right:=powerIntervalFromScaled (103/50:ℚ) (98703227549651,98988974024320)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(590785029/1000000000000:ℚ), (1490873611/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28793/300000:ℚ) (5907850290,5963494444)) (right:=powerIntervalFromScaled (28793/300000:ℚ) (5907850290,5963494444)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(81618257290353/10000000000000:ℚ), (24748734379691/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23832531128783/2500000000000:ℚ), (14502758346499/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53111773643/5000000000000:ℚ), (106834077227/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) (right:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6917808517/156250000000:ℚ), (27856985637/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(4744220637247/500000000000:ℚ), (14447415878363/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (4744220637247/500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight8Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((71593/300000 : ℝ)^p+(28793/300000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (71593/300000 : ℝ)
  have h0 : (⟨(71593/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71593/300000:ℚ)
  let v2 : ℝ := (28793/300000 : ℝ)
  have h2 : (⟨(28793/300000:ℚ), (28793/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28793/300000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53111773643/5000000000000:ℚ), (106834077227/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) (right:=powerIntervalFromScaled (71593/300000:ℚ) (106223547286,106834077227)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(590785029/1000000000000:ℚ), (1490873611/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28793/300000:ℚ) (5907850290,5963494444)) (right:=powerIntervalFromScaled (28793/300000:ℚ) (5907850290,5963494444)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(14016424697/1250000000000:ℚ), (112797571671/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(8185592023/625000000000:ℚ), (132198753999/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(81612349440063/10000000000000:ℚ), (8182897050729/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) (right:=powerIntervalFromScaled (97/50:ℚ) (81612349440063,81828970507290)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(170080136233091/5000000000000:ℚ), (170695232478207/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-170629747742023/5000000000000:ℚ), (-340028073712183/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-340028073712183/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight8Data : MinorBoxPowers := ⟨⟨(106223547286,106834077227),(106223547286,106834077227)⟩,⟨(81612349440063,81828970507290),(81612349440063,81828970507290)⟩,⟨(5907850290,5963494444),(5907850290,5963494444)⟩,⟨(4055326398688,4067837640525),(4055326398688,4067837640525)⟩,⟨(344123544851715,344411427720063),(345666033245476,345955572162076)⟩⟩

private theorem minor310Cell17Weight8 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(28793/300000 : ℝ)^p) : minorWeight p x y z≤(118208641/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(28793/300000:ℚ), (71593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(28793/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight8First p hp y hy)
  have boundY : minorWeight p (71593/300000 : ℝ) y (28793/300000 : ℝ)≤minorWeight p (71593/300000 : ℝ) (97/50 : ℝ) (28793/300000 : ℝ) := by
    rw [minorWeight_swap p (71593/300000 : ℝ) y,minorWeight_swap p (71593/300000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(71593/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (71593/300000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (28793/300000:ℚ))
  have exactUpper : ((minor310Cell17Weight8Data.range (RatInterval.point (71593/300000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (28793/300000:ℚ))).hi:ℝ)≤
      (((118208641/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight9Corner0 : MinorBoxPowers := ⟨⟨(12243475279541,12246604692322),(12243475279541,12246604692322)⟩,⟨(12243475279541,12246604692322),(12243475279541,12246604692322)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(11609636539595,11615572107273),(11609636539595,11615572107273)⟩,⟨(129459211560651,129537581185672),(129585550399766,129664026395226)⟩⟩
private theorem minor310Cell17Weight9Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (767942469/10000000000 : ℝ)≤minorWeight p (319793/300000 : ℝ) (319793/300000 : ℝ) (380593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (319793/300000:ℚ))
    (RatInterval.point_contains (319793/300000:ℚ)) (RatInterval.point_contains (380593/300000:ℚ))
  have h0 : (((767942469/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight9Corner0.range
    (RatInterval.point (319793/300000:ℚ)) (RatInterval.point (319793/300000:ℚ))
    (RatInterval.point (380593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight9Corner1 : MinorBoxPowers := ⟨⟨(12243475279541,12246604692322),(12243475279541,12246604692322)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(14226887469813,14244074791170),(14226887469813,14244074791170)⟩,⟨(175239651995724,175358282955429),(175474797717965,175593643508793)⟩⟩
private theorem minor310Cell17Weight9Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (767942469/10000000000 : ℝ)≤minorWeight p (319793/300000 : ℝ) (380593/300000 : ℝ) (380593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (319793/300000:ℚ))
    (RatInterval.point_contains (380593/300000:ℚ)) (RatInterval.point_contains (380593/300000:ℚ))
  have h0 : (((767942469/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight9Corner1.range
    (RatInterval.point (319793/300000:ℚ)) (RatInterval.point (380593/300000:ℚ))
    (RatInterval.point (380593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight9Corner2 : MinorBoxPowers := ⟨⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(12243475279541,12246604692322),(12243475279541,12246604692322)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(14226887469813,14244074791170),(14226887469813,14244074791170)⟩,⟨(175239651995724,175358282955429),(175474797717965,175593643508793)⟩⟩
private theorem minor310Cell17Weight9Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (767942469/10000000000 : ℝ)≤minorWeight p (380593/300000 : ℝ) (319793/300000 : ℝ) (380593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (380593/300000:ℚ))
    (RatInterval.point_contains (319793/300000:ℚ)) (RatInterval.point_contains (380593/300000:ℚ))
  have h0 : (((767942469/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight9Corner2.range
    (RatInterval.point (380593/300000:ℚ)) (RatInterval.point (319793/300000:ℚ))
    (RatInterval.point (380593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight9Corner3 : MinorBoxPowers := ⟨⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(21251014509499,21271250691381),(21251014509499,21271250691381)⟩,⟨(17434165694027,17467384712752),(17434165694027,17467384712752)⟩,⟨(226493554145108,226660624674531),(226856947407385,227024372001378)⟩⟩
private theorem minor310Cell17Weight9Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (767942469/10000000000 : ℝ)≤minorWeight p (380593/300000 : ℝ) (380593/300000 : ℝ) (380593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (380593/300000:ℚ))
    (RatInterval.point_contains (380593/300000:ℚ)) (RatInterval.point_contains (380593/300000:ℚ))
  have h0 : (((767942469/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight9Corner3.range
    (RatInterval.point (380593/300000:ℚ)) (RatInterval.point (380593/300000:ℚ))
    (RatInterval.point (380593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight9 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(319793/300000:ℚ), (380593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(319793/300000:ℚ), (380593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(319793/300000:ℚ), (380593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (767942469/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(319793/300000:ℚ), (380593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight9Corner0Sound p hp) (minor310Cell17Weight9Corner1Sound p hp) (minor310Cell17Weight9Corner2Sound p hp) (minor310Cell17Weight9Corner3Sound p hp)


private def minor310Cell17Weight10Corner0 : MinorBoxPowers := ⟨⟨(4449527111014,4454073152329),(4449527111014,4454073152329)⟩,⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(7024605005896,7033077183853),(7024605005896,7033077183853)⟩,⟨(45507497754147,45523797019995),(45532945717645,45549260115948)⟩⟩
private theorem minor310Cell17Weight10Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (284865099/2000000000 : ℝ)≤minorWeight p (77469/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (77469/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((284865099/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight10Corner0.range
    (RatInterval.point (77469/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight10Corner1 : MinorBoxPowers := ⟨⟨(4449527111014,4454073152329),(4449527111014,4454073152329)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(7806605797160,7813205962107),(7806605797160,7813205962107)⟩,⟨(54758225884156,54780234059291),(54787115119076,54809141737055)⟩⟩
private theorem minor310Cell17Weight10Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (284865099/2000000000 : ℝ)≤minorWeight p (77469/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (77469/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((284865099/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight10Corner1.range
    (RatInterval.point (77469/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight10Corner2 : MinorBoxPowers := ⟨⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(8272628065732,8277983935422),(8272628065732,8277983935422)⟩,⟨(53493939620569,53515144234418),(53516660116883,53537879109680)⟩⟩
private theorem minor310Cell17Weight10Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (284865099/2000000000 : ℝ)≤minorWeight p (89069/100000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (89069/100000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((284865099/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight10Corner2.range
    (RatInterval.point (89069/100000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight10Corner3 : MinorBoxPowers := ⟨⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(9193562650354,9196201285400),(9193562650354,9196201285400)⟩,⟨(63338989658005,63366626523697),(63364867246494,63392521522880)⟩⟩
private theorem minor310Cell17Weight10Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (284865099/2000000000 : ℝ)≤minorWeight p (89069/100000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (89069/100000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((284865099/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight10Corner3.range
    (RatInterval.point (89069/100000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight10 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(77469/100000:ℚ), (89069/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (284865099/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight10Corner0Sound p hp) (minor310Cell17Weight10Corner1Sound p hp) (minor310Cell17Weight10Corner2Sound p hp) (minor310Cell17Weight10Corner3Sound p hp)


private def minor310Cell17Weight11Corner0 : MinorBoxPowers := ⟨⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(8976931329552,8980238604830),(8976931329552,8980238604830)⟩,⟨(44335428716639,44351034697400),(44355145509635,44370763092928)⟩⟩
private theorem minor310Cell17Weight11Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1748306723/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (89069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89069/100000:ℚ))
  have h0 : (((1748306723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight11Corner1 : MinorBoxPowers := ⟨⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(9976271135413,9976352025468),(9976271135413,9976352025468)⟩,⟨(53493939620569,53515144234418),(53516660116883,53537879109680)⟩⟩
private theorem minor310Cell17Weight11Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1748306723/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (89069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89069/100000:ℚ))
  have h0 : (((1748306723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight11Corner2 : MinorBoxPowers := ⟨⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(8641133100147,8642724733920),(8641133100147,8642724733920)⟩,⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(9976271135413,9976352025468),(9976271135413,9976352025468)⟩,⟨(53493939620569,53515144234418),(53516660116883,53537879109680)⟩⟩
private theorem minor310Cell17Weight11Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1748306723/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (89069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (89069/100000:ℚ))
  have h0 : (((1748306723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (89069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight11Corner3 : MinorBoxPowers := ⟨⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(11496361407934,11498385722231),(11496361407934,11498385722231)⟩,⟨(6926800830910,6930008927185),(6926800830910,6930008927185)⟩,⟨(11082957159123,11086860544388),(11082957159123,11086860544388)⟩,⟨(63338989658005,63366626523697),(63364867246494,63392521522880)⟩⟩
private theorem minor310Cell17Weight11Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1748306723/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (89069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (89069/100000:ℚ))
  have h0 : (((1748306723/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (89069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight11 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(77469/100000:ℚ), (89069/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1748306723/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(77469/100000:ℚ), (89069/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight11Corner0Sound p hp) (minor310Cell17Weight11Corner1Sound p hp) (minor310Cell17Weight11Corner2Sound p hp) (minor310Cell17Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell17Weight12First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (27031/100000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (27031/100000 : ℝ)
  have h2 : (⟨(27031/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27031/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(414762459/2500000000000:ℚ), (158540116321/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6431/100000:ℚ) (1659049836,1677360141)) (right:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(77680803203887/10000000000000:ℚ), (19470533413263/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) (right:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77682462253723/10000000000000:ℚ), (78040673769373/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22683278978087/2500000000000:ℚ), (45731834828853/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(157712683343/10000000000000:ℚ), (158540116321/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) (right:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(657346464173/10000000000000:ℚ), (165357341323/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5629480409191/625000000000:ℚ), (90806323193533/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5629480409191/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight12Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27031/100000 : ℝ)^p+(191/100 : ℝ)^p) (27031/100000 : ℝ) := by
  let v0 : ℝ := (27031/100000 : ℝ)
  have h0 : (⟨(27031/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27031/100000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(157712683343/10000000000000:ℚ), (158540116321/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) (right:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(77680803203887/10000000000000:ℚ), (19470533413263/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) (right:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7783851588723/1000000000000:ℚ), (78040673769373/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22728846639071/2500000000000:ℚ), (45731834828853/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(657346464173/10000000000000:ℚ), (165357341323/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5640872324437/625000000000:ℚ), (90806323193533/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5640872324437/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight12Data : MinorBoxPowers := ⟨⟨(157712683343,158540116321),(157712683343,158540116321)⟩,⟨(157712683343,158540116321),(157712683343,158540116321)⟩,⟨(77680803203887,77882133653052),(77680803203887,77882133653052)⟩,⟨(465891505121,470792889398),(465891505121,470792889398)⟩,⟨(318096079648162,318356271620099),(319491697268827,319753361622737)⟩⟩

private theorem minor310Cell17Weight12 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(14800337/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight12First p hp y hy)
  have boundY : minorWeight p (27031/100000 : ℝ) y (191/100 : ℝ)≤minorWeight p (27031/100000 : ℝ) (27031/100000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (27031/100000 : ℝ) y,minorWeight_swap p (27031/100000 : ℝ) (27031/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27031/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (27031/100000:ℚ)) (RatInterval.point_contains (27031/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell17Weight12Data.range (RatInterval.point (27031/100000:ℚ)) (RatInterval.point (27031/100000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((14800337/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight13First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(6431/100000 : ℝ)^p) (27031/100000 : ℝ) := by
  let v0 : ℝ := (6431/100000 : ℝ)
  have h0 : (⟨(6431/100000:ℚ), (6431/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6431/100000:ℚ)
  let v2 : ℝ := (27031/100000 : ℝ)
  have h2 : (⟨(27031/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27031/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(77680803203887/10000000000000:ℚ), (6477151225671/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) (right:=powerIntervalFromScaled (209/100:ℚ) (103329287416253,103634419610736)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(414762459/2500000000000:ℚ), (1677360141/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6431/100000:ℚ) (1659049836,1677360141)) (right:=powerIntervalFromScaled (6431/100000:ℚ) (1659049836,1677360141)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(77682462253723/10000000000000:ℚ), (103636096970877/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(22683278978087/2500000000000:ℚ), (30365376412467/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(157712683343/10000000000000:ℚ), (158540116321/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) (right:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(657346464173/10000000000000:ℚ), (165357341323/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5629480409191/625000000000:ℚ), (24160831837139/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5629480409191/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight13Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27031/100000 : ℝ)^p+(6431/100000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (27031/100000 : ℝ)
  have h0 : (⟨(27031/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27031/100000:ℚ)
  let v2 : ℝ := (6431/100000 : ℝ)
  have h2 : (⟨(6431/100000:ℚ), (6431/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (6431/100000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(157712683343/10000000000000:ℚ), (158540116321/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) (right:=powerIntervalFromScaled (27031/100000:ℚ) (157712683343,158540116321)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(414762459/2500000000000:ℚ), (1677360141/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6431/100000:ℚ) (1659049836,1677360141)) (right:=powerIntervalFromScaled (6431/100000:ℚ) (1659049836,1677360141)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(159371733179/10000000000000:ℚ), (80108738231/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(186146184353/10000000000000:ℚ), (93887441207/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(77680803203887/10000000000000:ℚ), (19470533413263/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) (right:=powerIntervalFromScaled (191/100:ℚ) (77680803203887,77882133653052)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(323773587753801/10000000000000:ℚ), (324924261600533/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-16236905770809/500000000000:ℚ), (-323585812871387/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-323585812871387/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight13Data : MinorBoxPowers := ⟨⟨(157712683343,158540116321),(157712683343,158540116321)⟩,⟨(77680803203887,77882133653052),(77680803203887,77882133653052)⟩,⟨(1659049836,1677360141),(1659049836,1677360141)⟩,⟨(4608010948626,4620212176779),(4608010948626,4620212176779)⟩,⟨(317024827369184,317283890148200),(318412975545832,318673501717274)⟩⟩

private theorem minor310Cell17Weight13 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(6431/100000 : ℝ)^p) : minorWeight p x y z≤(29147321/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(6431/100000:ℚ), (27031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(6431/100000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight13First p hp y hy)
  have boundY : minorWeight p (27031/100000 : ℝ) y (6431/100000 : ℝ)≤minorWeight p (27031/100000 : ℝ) (191/100 : ℝ) (6431/100000 : ℝ) := by
    rw [minorWeight_swap p (27031/100000 : ℝ) y,minorWeight_swap p (27031/100000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(27031/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (27031/100000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (6431/100000:ℚ))
  have exactUpper : ((minor310Cell17Weight13Data.range (RatInterval.point (27031/100000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (6431/100000:ℚ))).hi:ℝ)≤
      (((29147321/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight14Corner0 : MinorBoxPowers := ⟨⟨(10624642128923,10625454984571),(10624642128923,10625454984571)⟩,⟨(10624642128923,10625454984571),(10624642128923,10625454984571)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(10456912681431,10458512789101),(10456912681431,10458512789101)⟩,⟨(126323352653269,126399091473747),(126454422478933,126530270893862)⟩⟩
private theorem minor310Cell17Weight14Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (688870261/10000000000 : ℝ)≤minorWeight p (101931/100000 : ℝ) (101931/100000 : ℝ) (131531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (101931/100000:ℚ))
    (RatInterval.point_contains (101931/100000:ℚ)) (RatInterval.point_contains (131531/100000:ℚ))
  have h0 : (((688870261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight14Corner0.range
    (RatInterval.point (101931/100000:ℚ)) (RatInterval.point (101931/100000:ℚ))
    (RatInterval.point (131531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight14Corner1 : MinorBoxPowers := ⟨⟨(10624642128923,10625454984571),(10624642128923,10625454984571)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(14084018511779,14100545842997),(14084018511779,14100545842997)⟩,⟨(194713885041045,194850551706946),(195012711982685,195149659114870)⟩⟩
private theorem minor310Cell17Weight14Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (688870261/10000000000 : ℝ)≤minorWeight p (101931/100000 : ℝ) (131531/100000 : ℝ) (131531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (101931/100000:ℚ))
    (RatInterval.point_contains (131531/100000:ℚ)) (RatInterval.point_contains (131531/100000:ℚ))
  have h0 : (((688870261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight14Corner1.range
    (RatInterval.point (101931/100000:ℚ)) (RatInterval.point (131531/100000:ℚ))
    (RatInterval.point (131531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight14Corner2 : MinorBoxPowers := ⟨⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(10624642128923,10625454984571),(10624642128923,10625454984571)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(14084018511779,14100545842997),(14084018511779,14100545842997)⟩,⟨(194713885041045,194850551706946),(195012711982685,195149659114870)⟩⟩
private theorem minor310Cell17Weight14Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (688870261/10000000000 : ℝ)≤minorWeight p (131531/100000 : ℝ) (101931/100000 : ℝ) (131531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (131531/100000:ℚ))
    (RatInterval.point_contains (101931/100000:ℚ)) (RatInterval.point_contains (131531/100000:ℚ))
  have h0 : (((688870261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight14Corner2.range
    (RatInterval.point (131531/100000:ℚ)) (RatInterval.point (101931/100000:ℚ))
    (RatInterval.point (131531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight14Corner3 : MinorBoxPowers := ⟨⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(23827643317154,23853779636613),(23827643317154,23853779636613)⟩,⟨(18969229588420,19010866753223),(18969229588420,19010866753223)⟩,⟨(274643997428974,274859106249884),(275151603784605,275367230342234)⟩⟩
private theorem minor310Cell17Weight14Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (688870261/10000000000 : ℝ)≤minorWeight p (131531/100000 : ℝ) (131531/100000 : ℝ) (131531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (131531/100000:ℚ))
    (RatInterval.point_contains (131531/100000:ℚ)) (RatInterval.point_contains (131531/100000:ℚ))
  have h0 : (((688870261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight14Corner3.range
    (RatInterval.point (131531/100000:ℚ)) (RatInterval.point (131531/100000:ℚ))
    (RatInterval.point (131531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight14 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(101931/100000:ℚ), (131531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(101931/100000:ℚ), (131531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(101931/100000:ℚ), (131531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (688870261/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(101931/100000:ℚ), (131531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight14Corner0Sound p hp) (minor310Cell17Weight14Corner1Sound p hp) (minor310Cell17Weight14Corner2Sound p hp) (minor310Cell17Weight14Corner3Sound p hp)


private def minor310Cell17Weight15Corner0 : MinorBoxPowers := ⟨⟨(4152915794993,4157520459511),(4152915794993,4157520459511)⟩,⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(6721927459125,6731046327710),(6721927459125,6731046327710)⟩,⟨(44920244635674,44936195634219),(44949530547232,44965498870815)⟩⟩
private theorem minor310Cell17Weight15Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (134782057/1000000000 : ℝ)≤minorWeight p (227407/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (227407/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((134782057/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight15Corner0.range
    (RatInterval.point (227407/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight15Corner1 : MinorBoxPowers := ⟨⟨(4152915794993,4157520459511),(4152915794993,4157520459511)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(7738315832018,7745090509417),(7738315832018,7745090509417)⟩,⟨(57354865285195,57378545323296),(57389843240840,57413545992375)⟩⟩
private theorem minor310Cell17Weight15Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (134782057/1000000000 : ℝ)≤minorWeight p (227407/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (227407/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((134782057/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight15Corner1.range
    (RatInterval.point (227407/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight15Corner2 : MinorBoxPowers := ⟨⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(8298922345569,8304205296973),(8298922345569,8304205296973)⟩,⟨(55261088091589,55283417806189),(55287049876395,55309396220904)⟩⟩
private theorem minor310Cell17Weight15Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (134782057/1000000000 : ℝ)≤minorWeight p (272207/300000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (272207/300000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((134782057/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight15Corner2.range
    (RatInterval.point (272207/300000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight15Corner3 : MinorBoxPowers := ⟨⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(9553760073418,9555248694257),(9553760073418,9555248694257)⟩,⟨(68710565624494,68741868683263),(68741765815835,68773090467184)⟩⟩
private theorem minor310Cell17Weight15Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (134782057/1000000000 : ℝ)≤minorWeight p (272207/300000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (272207/300000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((134782057/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight15Corner3.range
    (RatInterval.point (272207/300000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight15 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(227407/300000:ℚ), (272207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (134782057/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight15Corner0Sound p hp) (minor310Cell17Weight15Corner1Sound p hp) (minor310Cell17Weight15Corner2Sound p hp) (minor310Cell17Weight15Corner3Sound p hp)


private def minor310Cell17Weight16Corner0 : MinorBoxPowers := ⟨⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(8649911993054,8654194787342),(8649911993054,8654194787342)⟩,⟨(43026603942526,43041444415646),(43047711055449,43062563799804)⟩⟩
private theorem minor310Cell17Weight16Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1666080419/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (272207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (272207/300000:ℚ))
  have h0 : (((1666080419/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (272207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight16Corner1 : MinorBoxPowers := ⟨⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(9957821075642,9957964728033),(9957821075642,9957964728033)⟩,⟨(55261088091589,55283417806189),(55287049876395,55309396220904)⟩⟩
private theorem minor310Cell17Weight16Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1666080419/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (272207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (272207/300000:ℚ))
  have h0 : (((1666080419/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (272207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight16Corner2 : MinorBoxPowers := ⟨⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(8217913234312,8219947432834),(8217913234312,8219947432834)⟩,⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(9957821075642,9957964728033),(9957821075642,9957964728033)⟩,⟨(55261088091589,55283417806189),(55287049876395,55309396220904)⟩⟩
private theorem minor310Cell17Weight16Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1666080419/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (272207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (272207/300000:ℚ))
  have h0 : (((1666080419/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (272207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight16Corner3 : MinorBoxPowers := ⟨⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(12027323189102,12030126791777),(12027323189102,12030126791777)⟩,⟨(7346355242643,7349212639082),(7346355242643,7349212639082)⟩,⟨(11458149944782,11463492420981),(11458149944782,11463492420981)⟩,⟨(68710565624494,68741868683263),(68741765815835,68773090467184)⟩⟩
private theorem minor310Cell17Weight16Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1666080419/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (272207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (272207/300000:ℚ))
  have h0 : (((1666080419/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (272207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight16 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(227407/300000:ℚ), (272207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1666080419/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(227407/300000:ℚ), (272207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight16Corner0Sound p hp) (minor310Cell17Weight16Corner1Sound p hp) (minor310Cell17Weight16Corner2Sound p hp) (minor310Cell17Weight16Corner3Sound p hp)


private theorem minor310Cell17Weight17First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (90593/300000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (90593/300000 : ℝ)
  have h2 : (⟨(90593/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (90593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(38617677/2000000000000:ℚ), (225193416437/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9793/300000:ℚ) (193088385,195749643)) (right:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(36940440574851/5000000000000:ℚ), (37033836271599/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) (right:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73881074238087/10000000000000:ℚ), (14858573191927/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17258618942017/2000000000000:ℚ), (87071238904693/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(224117403971/10000000000000:ℚ), (225193416437/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) (right:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(934121339751/10000000000000:ℚ), (7339897917/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85353587776709/10000000000000:ℚ), (43068558782471/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85353587776709/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight17Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((90593/300000 : ℝ)^p+(47/25 : ℝ)^p) (90593/300000 : ℝ) := by
  let v0 : ℝ := (90593/300000 : ℝ)
  have h0 : (⟨(90593/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (90593/300000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(224117403971/10000000000000:ℚ), (225193416437/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) (right:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(36940440574851/5000000000000:ℚ), (37033836271599/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) (right:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74104998553673/10000000000000:ℚ), (14858573191927/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8655463831069/1000000000000:ℚ), (87071238904693/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(934121339751/10000000000000:ℚ), (7339897917/78125000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(42807565688657/5000000000000:ℚ), (43068558782471/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (42807565688657/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight17Data : MinorBoxPowers := ⟨⟨(224117403971,225193416437),(224117403971,225193416437)⟩,⟨(224117403971,225193416437),(224117403971,225193416437)⟩,⟨(73880881149702,74067672543198),(73880881149702,74067672543198)⟩,⟨(604028762006,609842703158),(604028762006,609842703158)⟩,⟨(293312713163059,293547006006276),(294569645265192,294805240041711)⟩⟩

private theorem minor310Cell17Weight17 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(10395777/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight17First p hp y hy)
  have boundY : minorWeight p (90593/300000 : ℝ) y (47/25 : ℝ)≤minorWeight p (90593/300000 : ℝ) (90593/300000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (90593/300000 : ℝ) y,minorWeight_swap p (90593/300000 : ℝ) (90593/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(90593/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (90593/300000:ℚ)) (RatInterval.point_contains (90593/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell17Weight17Data.range (RatInterval.point (90593/300000:ℚ)) (RatInterval.point (90593/300000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((10395777/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight18First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(9793/300000 : ℝ)^p) (90593/300000 : ℝ) := by
  let v0 : ℝ := (9793/300000 : ℝ)
  have h0 : (⟨(9793/300000:ℚ), (9793/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9793/300000:ℚ)
  let v2 : ℝ := (90593/300000 : ℝ)
  have h2 : (⟨(90593/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (90593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(36940440574851/5000000000000:ℚ), (54213488659501/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) (right:=powerIntervalFromScaled (53/25:ℚ) (108101571493502,108426977319002)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(38617677/2000000000000:ℚ), (195749643/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9793/300000:ℚ) (193088385,195749643)) (right:=powerIntervalFromScaled (9793/300000:ℚ) (193088385,195749643)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(73881074238087/10000000000000:ℚ), (21685434613729/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17258618942017/2000000000000:ℚ), (31769161709113/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(224117403971/10000000000000:ℚ), (225193416437/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) (right:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(934121339751/10000000000000:ℚ), (7339897917/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85353587776709/10000000000000:ℚ), (126142525496701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85353587776709/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight18Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((90593/300000 : ℝ)^p+(9793/300000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (90593/300000 : ℝ)
  have h0 : (⟨(90593/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (90593/300000:ℚ)
  let v2 : ℝ := (9793/300000 : ℝ)
  have h2 : (⟨(9793/300000:ℚ), (9793/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (9793/300000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(224117403971/10000000000000:ℚ), (225193416437/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) (right:=powerIntervalFromScaled (90593/300000:ℚ) (224117403971,225193416437)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(38617677/2000000000000:ℚ), (195749643/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (9793/300000:ℚ) (193088385,195749643)) (right:=powerIntervalFromScaled (9793/300000:ℚ) (193088385,195749643)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(56077623089/2500000000000:ℚ), (88042643/3906250000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(261994655071/10000000000000:ℚ), (132078051323/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(36940440574851/5000000000000:ℚ), (37033836271599/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) (right:=powerIntervalFromScaled (47/25:ℚ) (73880881149702,74067672543198)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(307935512631957/10000000000000:ℚ), (309010329850223/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-19296770949697/625000000000:ℚ), (-307671356529311/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-307671356529311/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight18Data : MinorBoxPowers := ⟨⟨(224117403971,225193416437),(224117403971,225193416437)⟩,⟨(73880881149702,74067672543198),(73880881149702,74067672543198)⟩,⟨(193088385,195749643),(193088385,195749643)⟩,⟨(5150410073737,5162086573557),(5150410073737,5162086573557)⟩,⟨(291825902158134,292058656604486),(293073113103165,293307157912496)⟩⟩

private theorem minor310Cell17Weight18 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(9793/300000 : ℝ)^p) : minorWeight p x y z≤(176889253/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(9793/300000:ℚ), (90593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(9793/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight18First p hp y hy)
  have boundY : minorWeight p (90593/300000 : ℝ) y (9793/300000 : ℝ)≤minorWeight p (90593/300000 : ℝ) (47/25 : ℝ) (9793/300000 : ℝ) := by
    rw [minorWeight_swap p (90593/300000 : ℝ) y,minorWeight_swap p (90593/300000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(90593/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (90593/300000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (9793/300000:ℚ))
  have exactUpper : ((minor310Cell17Weight18Data.range (RatInterval.point (90593/300000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (9793/300000:ℚ))).hi:ℝ)≤
      (((176889253/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight19Corner0 : MinorBoxPowers := ⟨⟨(9157751718040,9158767838976),(9157751718040,9158767838976)⟩,⟨(9157751718040,9158767838976),(9157751718040,9158767838976)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(9370510942903,9372590514587),(9370510942903,9372590514587)⟩,⟨(125610759405890,125685902952952),(125775330198381,125850611136937)⟩⟩
private theorem minor310Cell17Weight19Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (124057111/2000000000 : ℝ)≤minorWeight p (291793/300000 : ℝ) (291793/300000 : ℝ) (408593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (291793/300000:ℚ))
    (RatInterval.point_contains (291793/300000:ℚ)) (RatInterval.point_contains (408593/300000:ℚ))
  have h0 : (((124057111/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight19Corner0.range
    (RatInterval.point (291793/300000:ℚ)) (RatInterval.point (291793/300000:ℚ))
    (RatInterval.point (408593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight19Corner1 : MinorBoxPowers := ⟨⟨(9157751718040,9158767838976),(9157751718040,9158767838976)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(13888009121174,13903639100692),(13888009121174,13903639100692)⟩,⟨(218328152842568,218487304377904),(218722245490280,218881777587874)⟩⟩
private theorem minor310Cell17Weight19Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (124057111/2000000000 : ℝ)≤minorWeight p (291793/300000 : ℝ) (408593/300000 : ℝ) (408593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (291793/300000:ℚ))
    (RatInterval.point_contains (408593/300000:ℚ)) (RatInterval.point_contains (408593/300000:ℚ))
  have h0 : (((124057111/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight19Corner1.range
    (RatInterval.point (291793/300000:ℚ)) (RatInterval.point (408593/300000:ℚ))
    (RatInterval.point (408593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight19Corner2 : MinorBoxPowers := ⟨⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(9157751718040,9158767838976),(9157751718040,9158767838976)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(13888009121174,13903639100692),(13888009121174,13903639100692)⟩,⟨(218328152842568,218487304377904),(218722245490280,218881777587874)⟩⟩
private theorem minor310Cell17Weight19Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (124057111/2000000000 : ℝ)≤minorWeight p (408593/300000 : ℝ) (291793/300000 : ℝ) (408593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (408593/300000:ℚ))
    (RatInterval.point_contains (291793/300000:ℚ)) (RatInterval.point_contains (408593/300000:ℚ))
  have h0 : (((124057111/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight19Corner2.range
    (RatInterval.point (408593/300000:ℚ)) (RatInterval.point (291793/300000:ℚ))
    (RatInterval.point (408593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight19Corner3 : MinorBoxPowers := ⟨⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(26610283783642,26643187722997),(26610283783642,26643187722997)⟩,⟨(20578814048229,20629737419883),(20578814048229,20629737419883)⟩,⟨(330799921340754,331073568561859),(331489173479833,331763554062669)⟩⟩
private theorem minor310Cell17Weight19Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (124057111/2000000000 : ℝ)≤minorWeight p (408593/300000 : ℝ) (408593/300000 : ℝ) (408593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (408593/300000:ℚ))
    (RatInterval.point_contains (408593/300000:ℚ)) (RatInterval.point_contains (408593/300000:ℚ))
  have h0 : (((124057111/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight19Corner3.range
    (RatInterval.point (408593/300000:ℚ)) (RatInterval.point (408593/300000:ℚ))
    (RatInterval.point (408593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight19 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(291793/300000:ℚ), (408593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(291793/300000:ℚ), (408593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(291793/300000:ℚ), (408593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (124057111/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(291793/300000:ℚ), (408593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight19Corner0Sound p hp) (minor310Cell17Weight19Corner1Sound p hp) (minor310Cell17Weight19Corner2Sound p hp) (minor310Cell17Weight19Corner3Sound p hp)


private def minor310Cell17Weight20Corner0 : MinorBoxPowers := ⟨⟨(3870136384140,3874772074351),(3870136384140,3874772074351)⟩,⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(6426728983745,6436433851842),(6426728983745,6436433851842)⟩,⟨(44474346714628,44490034487104),(44507428657334,44523135922834)⟩⟩
private theorem minor310Cell17Weight20Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (636256297/5000000000 : ℝ)≤minorWeight p (222407/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (222407/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((636256297/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight20Corner0.range
    (RatInterval.point (222407/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight20Corner1 : MinorBoxPowers := ⟨⟨(3870136384140,3874772074351),(3870136384140,3874772074351)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(7664478236361,7671439294009),(7664478236361,7671439294009)⟩,⟨(60163909817484,60189429754068),(60205512543847,60231059966572)⟩⟩
private theorem minor310Cell17Weight20Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (636256297/5000000000 : ℝ)≤minorWeight p (222407/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (222407/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((636256297/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight20Corner1.range
    (RatInterval.point (222407/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight20Corner2 : MinorBoxPowers := ⟨⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(8319524676513,8324750296157),(8319524676513,8324750296157)⟩,⟨(57215756483934,57239346239707),(57244958618673,57268567320156)⟩⟩
private theorem minor310Cell17Weight20Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (636256297/5000000000 : ℝ)≤minorWeight p (277207/300000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (277207/300000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((636256297/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight20Corner2.range
    (RatInterval.point (277207/300000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight20Corner3 : MinorBoxPowers := ⟨⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(9921814967035,9922080767828),(9921814967035,9922080767828)⟩,⟨(74449345170915,74484674694493),(74486423860229,74521779748283)⟩⟩
private theorem minor310Cell17Weight20Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (636256297/5000000000 : ℝ)≤minorWeight p (277207/300000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (277207/300000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((636256297/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight20Corner3.range
    (RatInterval.point (277207/300000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight20 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(222407/300000:ℚ), (277207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (636256297/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight20Corner0Sound p hp) (minor310Cell17Weight20Corner1Sound p hp) (minor310Cell17Weight20Corner2Sound p hp) (minor310Cell17Weight20Corner3Sound p hp)


private def minor310Cell17Weight21Corner0 : MinorBoxPowers := ⟨⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(8329831599174,8335028471727),(8329831599174,8335028471727)⟩,⟨(41872034402753,41886207396417),(41894132890259,41908318589485)⟩⟩
private theorem minor310Cell17Weight21Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (794432419/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (277207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (277207/300000:ℚ))
  have h0 : (((794432419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (277207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight21Corner1 : MinorBoxPowers := ⟨⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(9934106940856,9934331091804),(9934106940856,9934331091804)⟩,⟨(57215756483934,57239346239707),(57244958618673,57268567320156)⟩⟩
private theorem minor310Cell17Weight21Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (794432419/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (277207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (277207/300000:ℚ))
  have h0 : (((794432419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (277207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight21Corner2 : MinorBoxPowers := ⟨⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(7809110644720,7811546265686),(7809110644720,7811546265686)⟩,⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(9934106940856,9934331091804),(9934106940856,9934331091804)⟩,⟨(57215756483934,57239346239707),(57244958618673,57268567320156)⟩⟩
private theorem minor310Cell17Weight21Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (794432419/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (277207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (277207/300000:ℚ))
  have h0 : (((794432419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (277207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight21Corner3 : MinorBoxPowers := ⟨⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(12574826879813,12578465085223),(12574826879813,12578465085223)⟩,⟨(7782986545784,7785446917320),(7782986545784,7785446917320)⟩,⟨(11840503553926,11847356040447),(11840503553926,11847356040447)⟩,⟨(74449345170915,74484674694493),(74486423860229,74521779748283)⟩⟩
private theorem minor310Cell17Weight21Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (794432419/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (277207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (277207/300000:ℚ))
  have h0 : (((794432419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (277207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight21 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(222407/300000:ℚ), (277207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (794432419/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(222407/300000:ℚ), (277207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight21Corner0Sound p hp) (minor310Cell17Weight21Corner1Sound p hp) (minor310Cell17Weight21Corner2Sound p hp) (minor310Cell17Weight21Corner3Sound p hp)


private theorem minor310Cell17Weight22First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (100093/300000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (100093/300000 : ℝ)
  have h2 : (⟨(100093/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1413/5000000000000:ℚ), (154428982701/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (293/300000:ℚ) (2826,2909)) (right:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17552542944047/2500000000000:ℚ), (35191576839223/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) (right:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35105085889507/5000000000000:ℚ), (8836501455481/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1281335634967/156250000000:ℚ), (8285103764659/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(307504826001/10000000000000:ℚ), (154428982701/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) (right:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(320420028693/2500000000000:ℚ), (644277715829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8071692520623/1000000000000:ℚ), (40784678765909/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8071692520623/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight22Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((100093/300000 : ℝ)^p+(37/20 : ℝ)^p) (100093/300000 : ℝ) := by
  let v0 : ℝ := (100093/300000 : ℝ)
  have h0 : (⟨(100093/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100093/300000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(307504826001/10000000000000:ℚ), (154428982701/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) (right:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(17552542944047/2500000000000:ℚ), (35191576839223/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) (right:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(70517676602189/10000000000000:ℚ), (8836501455481/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20591161567839/2500000000000:ℚ), (8285103764659/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(320420028693/2500000000000:ℚ), (644277715829/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(40538045419849/5000000000000:ℚ), (40784678765909/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (40538045419849/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight22Data : MinorBoxPowers := ⟨⟨(307504826001,308857965402),(307504826001,308857965402)⟩,⟨(307504826001,308857965402),(307504826001,308857965402)⟩,⟨(70210171776188,70383153678446),(70210171776188,70383153678446)⟩,⟨(763087019784,769817547962),(763087019784,769817547962)⟩,⟨(270400856686435,270611646407040),(271531594545432,271743533716702)⟩⟩

private theorem minor310Cell17Weight22 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(14234747/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight22First p hp y hy)
  have boundY : minorWeight p (100093/300000 : ℝ) y (37/20 : ℝ)≤minorWeight p (100093/300000 : ℝ) (100093/300000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (100093/300000 : ℝ) y,minorWeight_swap p (100093/300000 : ℝ) (100093/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(100093/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (100093/300000:ℚ)) (RatInterval.point_contains (100093/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell17Weight22Data.range (RatInterval.point (100093/300000:ℚ)) (RatInterval.point (100093/300000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((14234747/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight23First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(293/300000 : ℝ)^p) (100093/300000 : ℝ) := by
  let v0 : ℝ := (293/300000 : ℝ)
  have h0 : (⟨(293/300000:ℚ), (293/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (293/300000:ℚ)
  let v2 : ℝ := (100093/300000 : ℝ)
  have h2 : (⟨(100093/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(17552542944047/2500000000000:ℚ), (1771392578749/156250000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) (right:=powerIntervalFromScaled (43/20:ℚ) (113022534240892,113369125039936)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1413/5000000000000:ℚ), (2909/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (293/300000:ℚ) (2826,2909)) (right:=powerIntervalFromScaled (293/300000:ℚ) (2826,2909)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(35105085889507/5000000000000:ℚ), (22673825008569/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1281335634967/156250000000:ℚ), (26573722910043/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(307504826001/10000000000000:ℚ), (154428982701/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) (right:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(320420028693/2500000000000:ℚ), (644277715829/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8071692520623/1000000000000:ℚ), (131586934435443/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8071692520623/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight23Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((100093/300000 : ℝ)^p+(293/300000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (100093/300000 : ℝ)
  have h0 : (⟨(100093/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100093/300000:ℚ)
  let v2 : ℝ := (293/300000 : ℝ)
  have h2 : (⟨(293/300000:ℚ), (293/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (293/300000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(307504826001/10000000000000:ℚ), (154428982701/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) (right:=powerIntervalFromScaled (100093/300000:ℚ) (307504826001,308857965402)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1413/5000000000000:ℚ), (2909/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (293/300000:ℚ) (2826,2909)) (right:=powerIntervalFromScaled (293/300000:ℚ) (2826,2909)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(307504828827/10000000000000:ℚ), (308857968311/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(359165640069/10000000000000:ℚ), (361981538861/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(17552542944047/2500000000000:ℚ), (35191576839223/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) (right:=powerIntervalFromScaled (37/20:ℚ) (70210171776188,70383153678446)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(292635995963151/10000000000000:ℚ), (293638517146477/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-36659918938301/1250000000000:ℚ), (-29227401442429/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-29227401442429/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight23Data : MinorBoxPowers := ⟨⟨(307504826001,308857965402),(307504826001,308857965402)⟩,⟨(70210171776188,70383153678446),(70210171776188,70383153678446)⟩,⟨(2826,2909),(2826,2909)⟩,⟨(5680836614495,5691811149808),(5680836614495,5691811149808)⟩,⟨(268426357429176,268635142658994),(269545047105236,269754967596735)⟩⟩

private theorem minor310Cell17Weight23 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(293/300000 : ℝ)^p) : minorWeight p x y z≤(53010919/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(293/300000:ℚ), (100093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(293/300000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight23First p hp y hy)
  have boundY : minorWeight p (100093/300000 : ℝ) y (293/300000 : ℝ)≤minorWeight p (100093/300000 : ℝ) (37/20 : ℝ) (293/300000 : ℝ) := by
    rw [minorWeight_swap p (100093/300000 : ℝ) y,minorWeight_swap p (100093/300000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(100093/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (100093/300000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (293/300000:ℚ))
  have exactUpper : ((minor310Cell17Weight23Data.range (RatInterval.point (100093/300000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (293/300000:ℚ))).hi:ℝ)≤
      (((53010919/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell17Weight24Corner0 : MinorBoxPowers := ⟨⟨(7835294723294,7837705426383),(7835294723294,7837705426383)⟩,⟨(7835294723294,7837705426383),(7835294723294,7837705426383)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(8350461946372,8355601148381),(8350461946372,8355601148381)⟩,⟨(127274315609403,127350850308429),(127489465982840,127566180978781)⟩⟩
private theorem minor310Cell17Weight24Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (55157561/1000000000 : ℝ)≤minorWeight p (277793/300000 : ℝ) (277793/300000 : ℝ) (422593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (277793/300000:ℚ))
    (RatInterval.point_contains (277793/300000:ℚ)) (RatInterval.point_contains (422593/300000:ℚ))
  have h0 : (((55157561/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight24Corner0.range
    (RatInterval.point (277793/300000:ℚ)) (RatInterval.point (277793/300000:ℚ))
    (RatInterval.point (422593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight24Corner1 : MinorBoxPowers := ⟨⟨(7835294723294,7837705426383),(7835294723294,7837705426383)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(13639186569733,13653691140258),(13639186569733,13653691140258)⟩,⟨(246571305107995,246758138718524),(247089476034971,247276824955958)⟩⟩
private theorem minor310Cell17Weight24Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (55157561/1000000000 : ℝ)≤minorWeight p (277793/300000 : ℝ) (422593/300000 : ℝ) (422593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (277793/300000:ℚ))
    (RatInterval.point_contains (422593/300000:ℚ)) (RatInterval.point_contains (422593/300000:ℚ))
  have h0 : (((55157561/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight24Corner1.range
    (RatInterval.point (277793/300000:ℚ)) (RatInterval.point (422593/300000:ℚ))
    (RatInterval.point (422593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight24Corner2 : MinorBoxPowers := ⟨⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(7835294723294,7837705426383),(7835294723294,7837705426383)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(13639186569733,13653691140258),(13639186569733,13653691140258)⟩,⟨(246571305107995,246758138718524),(247089476034971,247276824955958)⟩⟩
private theorem minor310Cell17Weight24Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (55157561/1000000000 : ℝ)≤minorWeight p (422593/300000 : ℝ) (277793/300000 : ℝ) (422593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (422593/300000:ℚ))
    (RatInterval.point_contains (277793/300000:ℚ)) (RatInterval.point_contains (422593/300000:ℚ))
  have h0 : (((55157561/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight24Corner2.range
    (RatInterval.point (422593/300000:ℚ)) (RatInterval.point (277793/300000:ℚ))
    (RatInterval.point (422593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight24Corner3 : MinorBoxPowers := ⟨⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(29607497965895,29648103105052),(29607497965895,29648103105052)⟩,⟨(22263797299622,22324906448379),(22263797299622,22324906448379)⟩,⟨(395948247219257,396292622838916),(396863312530722,397208700719112)⟩⟩
private theorem minor310Cell17Weight24Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (55157561/1000000000 : ℝ)≤minorWeight p (422593/300000 : ℝ) (422593/300000 : ℝ) (422593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (422593/300000:ℚ))
    (RatInterval.point_contains (422593/300000:ℚ)) (RatInterval.point_contains (422593/300000:ℚ))
  have h0 : (((55157561/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight24Corner3.range
    (RatInterval.point (422593/300000:ℚ)) (RatInterval.point (422593/300000:ℚ))
    (RatInterval.point (422593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight24 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(277793/300000:ℚ), (422593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(277793/300000:ℚ), (422593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(277793/300000:ℚ), (422593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (55157561/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(277793/300000:ℚ), (422593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight24Corner0Sound p hp) (minor310Cell17Weight24Corner1Sound p hp) (minor310Cell17Weight24Corner2Sound p hp) (minor310Cell17Weight24Corner3Sound p hp)


private def minor310Cell17Weight25Corner0 : MinorBoxPowers := ⟨⟨(3600833130269,3605474154409),(3600833130269,3605474154409)⟩,⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(6138962359005,6149194015859),(6138962359005,6149194015859)⟩,⟨(44167040378094,44182547353710),(44203908293078,44219436932492)⟩⟩
private theorem minor310Cell17Weight25Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (119882251/1000000000 : ℝ)≤minorWeight p (72469/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (72469/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((119882251/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight25Corner0.range
    (RatInterval.point (72469/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight25Corner1 : MinorBoxPowers := ⟨⟨(3600833130269,3605474154409),(3600833130269,3605474154409)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(7585117526747,7592276205192),(7585117526747,7592276205192)⟩,⟨(63195007976089,63222548015188),(63243824384418,63271397243500)⟩⟩
private theorem minor310Cell17Weight25Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (119882251/1000000000 : ℝ)≤minorWeight p (72469/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (72469/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((119882251/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight25Corner1.range
    (RatInterval.point (72469/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight25Corner2 : MinorBoxPowers := ⟨⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(8334428818458,8339612854881),(8334428818458,8339612854881)⟩,⟨(59365972279970,59390966356330),(59398422636077,59423438048765)⟩⟩
private theorem minor310Cell17Weight25Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (119882251/1000000000 : ℝ)≤minorWeight p (94069/100000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (94069/100000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((119882251/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight25Corner2.range
    (RatInterval.point (94069/100000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight25Corner3 : MinorBoxPowers := ⟨⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(10296738739306,10297769950258),(10296738739306,10297769950258)⟩,⟨(80574490489024,80614232901277),(80618041338492,80657815531731)⟩⟩
private theorem minor310Cell17Weight25Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (119882251/1000000000 : ℝ)≤minorWeight p (94069/100000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (94069/100000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((119882251/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight25Corner3.range
    (RatInterval.point (94069/100000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight25 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(72469/100000:ℚ), (94069/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (119882251/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight25Corner0Sound p hp) (minor310Cell17Weight25Corner1Sound p hp) (minor310Cell17Weight25Corner2Sound p hp) (minor310Cell17Weight25Corner3Sound p hp)


private def minor310Cell17Weight26Corner0 : MinorBoxPowers := ⟨⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(8016651855324,8022702584702),(8016651855324,8022702584702)⟩,⟨(40866665159881,40880263054730),(40889377224105,40902988046845)⟩⟩
private theorem minor310Cell17Weight26Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1516288507/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (94069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94069/100000:ℚ))
  have h0 : (((1516288507/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight26Corner1 : MinorBoxPowers := ⟨⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(9905134278019,9905456516427),(9905134278019,9905456516427)⟩,⟨(59365972279970,59390966356330),(59398422636077,59423438048765)⟩⟩
private theorem minor310Cell17Weight26Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1516288507/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (94069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94069/100000:ℚ))
  have h0 : (((1516288507/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight26Corner2 : MinorBoxPowers := ⟨⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(7414456071279,7417253648492),(7414456071279,7417253648492)⟩,⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(9905134278019,9905456516427),(9905134278019,9905456516427)⟩,⟨(59365972279970,59390966356330),(59398422636077,59423438048765)⟩⟩
private theorem minor310Cell17Weight26Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1516288507/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (94069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (94069/100000:ℚ))
  have h0 : (((1516288507/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (94069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight26Corner3 : MinorBoxPowers := ⟨⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(13139146211946,13143676198076),(13139146211946,13143676198076)⟩,⟨(8237062941394,8239077697591),(8237062941394,8239077697591)⟩,⟨(12230051876272,12238486444992),(12230051876272,12238486444992)⟩,⟨(80574490489024,80614232901277),(80618041338492,80657815531731)⟩⟩
private theorem minor310Cell17Weight26Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1516288507/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (94069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (94069/100000:ℚ))
  have h0 : (((1516288507/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (94069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight26 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(72469/100000:ℚ), (94069/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1516288507/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(72469/100000:ℚ), (94069/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight26Corner0Sound p hp) (minor310Cell17Weight26Corner1Sound p hp) (minor310Cell17Weight26Corner2Sound p hp) (minor310Cell17Weight26Corner3Sound p hp)


private theorem minor310Cell17Weight27First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (36531/100000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (36531/100000 : ℝ)
  have h2 : (⟨(36531/100000:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36531/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (41163455467/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66666270038721/10000000000000:ℚ), (6682615023003/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) (right:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66666270038721/10000000000000:ℚ), (672377847847/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38933101702613/5000000000000:ℚ), (78802683767669/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(409979810831/10000000000000:ℚ), (41163455467/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) (right:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1708795851543/10000000000000:ℚ), (429334840521/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38074432021571/5000000000000:ℚ), (38546943958063/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38074432021571/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight27Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36531/100000 : ℝ)^p+(91/50 : ℝ)^p) (36531/100000 : ℝ) := by
  let v0 : ℝ := (36531/100000 : ℝ)
  have h0 : (⟨(36531/100000:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36531/100000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(409979810831/10000000000000:ℚ), (41163455467/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) (right:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66666270038721/10000000000000:ℚ), (6682615023003/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) (right:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4192265615597/625000000000:ℚ), (672377847847/100000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(19586264956069/2500000000000:ℚ), (78802683767669/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1708795851543/10000000000000:ℚ), (429334840521/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4789232528887/625000000000:ℚ), (38546943958063/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4789232528887/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight27Data : MinorBoxPowers := ⟨⟨(409979810831,411634554670),(409979810831,411634554670)⟩,⟨(409979810831,411634554670),(409979810831,411634554670)⟩,⟨(66666270038721,66826150230030),(66666270038721,66826150230030)⟩,⟨(943797230082,951431237070),(943797230082,951431237070)⟩,⟨(249277522524089,249467050240998),(250293655137993,250484196238864)⟩⟩

private theorem minor310Cell17Weight27 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(38167551/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight27First p hp y hy)
  have boundY : minorWeight p (36531/100000 : ℝ) y (91/50 : ℝ)≤minorWeight p (36531/100000 : ℝ) (36531/100000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (36531/100000 : ℝ) y,minorWeight_swap p (36531/100000 : ℝ) (36531/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36531/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (36531/100000:ℚ)) (RatInterval.point_contains (36531/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell17Weight27Data.range (RatInterval.point (36531/100000:ℚ)) (RatInterval.point (36531/100000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((38167551/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight28First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (36531/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (36531/100000 : ℝ)
  have h2 : (⟨(36531/100000:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36531/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66666270038721/10000000000000:ℚ), (118463346703143/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) (right:=powerIntervalFromScaled (109/50:ℚ) (118094635960330,118463346703143)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66666270038721/10000000000000:ℚ), (23692669340629/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38933101702613/5000000000000:ℚ), (69419521168043/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(409979810831/10000000000000:ℚ), (41163455467/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) (right:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1708795851543/10000000000000:ℚ), (429334840521/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38074432021571/5000000000000:ℚ), (137130246484543/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38074432021571/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight28Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36531/100000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (36531/100000 : ℝ)
  have h0 : (⟨(36531/100000:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36531/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(409979810831/10000000000000:ℚ), (41163455467/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) (right:=powerIntervalFromScaled (36531/100000:ℚ) (409979810831,411634554670)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(409979810831/10000000000000:ℚ), (25727159667/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(9577128381/200000000000:ℚ), (120608924519/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66666270038721/10000000000000:ℚ), (6682615023003/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) (right:=powerIntervalFromScaled (91/50:ℚ) (66666270038721,66826150230030)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(277865013521389/10000000000000:ℚ), (139399349379843/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-69579960585159/2500000000000:ℚ), (-277382577823313/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-277382577823313/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight28Data : MinorBoxPowers := ⟨⟨(409979810831,411634554670),(409979810831,411634554670)⟩,⟨(66666270038721,66826150230030),(66666270038721,66826150230030)⟩,⟨(0,2),(0,2)⟩,⟨(6197877895225,6208005373003),(6197877895225,6208005373003)⟩,⟨(246732118145839,246919111654124),(247733758137125,247921748142025)⟩⟩

private theorem minor310Cell17Weight28 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(251609131/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (36531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight28First p hp y hy)
  have boundY : minorWeight p (36531/100000 : ℝ) y (0 : ℝ)≤minorWeight p (36531/100000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (36531/100000 : ℝ) y,minorWeight_swap p (36531/100000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(36531/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (36531/100000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight28Data.range (RatInterval.point (36531/100000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((251609131/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight29Corner0 : MinorBoxPowers := ⟨⟨(6649951268663,6653373356484),(6649951268663,6653373356484)⟩,⟨(6649951268663,6653373356484),(6649951268663,6653373356484)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(7397225815788,7404841050445),(7397225815788,7404841050445)⟩,⟨(131323147651166,131403089552722),(131592520256528,131672689900202)⟩⟩
private theorem minor310Cell17Weight29Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (18994769/400000000 : ℝ)≤minorWeight p (87931/100000 : ℝ) (87931/100000 : ℝ) (145531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (87931/100000:ℚ))
    (RatInterval.point_contains (87931/100000:ℚ)) (RatInterval.point_contains (145531/100000:ℚ))
  have h0 : (((18994769/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight29Corner0.range
    (RatInterval.point (87931/100000:ℚ)) (RatInterval.point (87931/100000:ℚ))
    (RatInterval.point (145531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight29Corner1 : MinorBoxPowers := ⟨⟨(6649951268663,6653373356484),(6649951268663,6653373356484)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(13337975339447,13351138471573),(13337975339447,13351138471573)⟩,⟨(279989718270627,280210290557986),(280655555922758,280876810414098)⟩⟩
private theorem minor310Cell17Weight29Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (18994769/400000000 : ℝ)≤minorWeight p (87931/100000 : ℝ) (145531/100000 : ℝ) (145531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (87931/100000:ℚ))
    (RatInterval.point_contains (145531/100000:ℚ)) (RatInterval.point_contains (145531/100000:ℚ))
  have h0 : (((18994769/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight29Corner1.range
    (RatInterval.point (87931/100000:ℚ)) (RatInterval.point (145531/100000:ℚ))
    (RatInterval.point (145531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight29Corner2 : MinorBoxPowers := ⟨⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(6649951268663,6653373356484),(6649951268663,6653373356484)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(13337975339447,13351138471573),(13337975339447,13351138471573)⟩,⟨(279989718270627,280210290557986),(280655555922758,280876810414098)⟩⟩
private theorem minor310Cell17Weight29Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (18994769/400000000 : ℝ)≤minorWeight p (145531/100000 : ℝ) (87931/100000 : ℝ) (145531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145531/100000:ℚ))
    (RatInterval.point_contains (87931/100000:ℚ)) (RatInterval.point_contains (145531/100000:ℚ))
  have h0 : (((18994769/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight29Corner2.range
    (RatInterval.point (145531/100000:ℚ)) (RatInterval.point (87931/100000:ℚ))
    (RatInterval.point (145531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight29Corner3 : MinorBoxPowers := ⟨⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(32827897366048,32877204954005),(32827897366048,32877204954005)⟩,⟨(24025037802138,24097263342509),(24025037802138,24097263342509)⟩,⟨(471158112333601,471587283246860),(472350702220486,472781241899319)⟩⟩
private theorem minor310Cell17Weight29Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (18994769/400000000 : ℝ)≤minorWeight p (145531/100000 : ℝ) (145531/100000 : ℝ) (145531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145531/100000:ℚ))
    (RatInterval.point_contains (145531/100000:ℚ)) (RatInterval.point_contains (145531/100000:ℚ))
  have h0 : (((18994769/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight29Corner3.range
    (RatInterval.point (145531/100000:ℚ)) (RatInterval.point (145531/100000:ℚ))
    (RatInterval.point (145531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight29 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(87931/100000:ℚ), (145531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(87931/100000:ℚ), (145531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(87931/100000:ℚ), (145531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (18994769/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(87931/100000:ℚ), (145531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight29Corner0Sound p hp) (minor310Cell17Weight29Corner1Sound p hp) (minor310Cell17Weight29Corner2Sound p hp) (minor310Cell17Weight29Corner3Sound p hp)


private def minor310Cell17Weight30Corner0 : MinorBoxPowers := ⟨⟨(3344651658340,3349274191335),(3344651658340,3349274191335)⟩,⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(5858579800108,5869280526531),(5858579800108,5869280526531)⟩,⟨(43996097030463,44011503653981),(44036772045811,44052202533334)⟩⟩
private theorem minor310Cell17Weight30Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1127100607/10000000000 : ℝ)≤minorWeight p (212407/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (212407/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1127100607/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight30Corner0.range
    (RatInterval.point (212407/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight30Corner1 : MinorBoxPowers := ⟨⟨(3344651658340,3349274191335),(3344651658340,3349274191335)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(7500260408098,7507627266124),(7500260408098,7507627266124)⟩,⟨(66458261918190,66488015182857),(66514936606992,66544728650230)⟩⟩
private theorem minor310Cell17Weight30Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1127100607/10000000000 : ℝ)≤minorWeight p (212407/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (212407/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1127100607/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight30Corner1.range
    (RatInterval.point (212407/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight30Corner2 : MinorBoxPowers := ⟨⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(8343630269939,8348788588604),(8343630269939,8348788588604)⟩,⟨(61720338867955,61746891701139),(61756053412273,61782630056624)⟩⟩
private theorem minor310Cell17Weight30Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1127100607/10000000000 : ℝ)≤minorWeight p (287207/300000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (287207/300000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1127100607/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight30Corner2.range
    (RatInterval.point (287207/300000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight30Corner3 : MinorBoxPowers := ⟨⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(10679263423099,10681667214348),(10679263423099,10681667214348)⟩,⟨(87105858742986,87150427945963),(87156514827276,87201121930249)⟩⟩
private theorem minor310Cell17Weight30Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1127100607/10000000000 : ℝ)≤minorWeight p (287207/300000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (287207/300000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1127100607/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight30Corner3.range
    (RatInterval.point (287207/300000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight30 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(212407/300000:ℚ), (287207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1127100607/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight30Corner0Sound p hp) (minor310Cell17Weight30Corner1Sound p hp) (minor310Cell17Weight30Corner2Sound p hp) (minor310Cell17Weight30Corner3Sound p hp)


private def minor310Cell17Weight31Corner0 : MinorBoxPowers := ⟨⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(7710334059338,7717179651587),(7710334059338,7717179651587)⟩,⟨(40005982881622,40019093083994),(40028948560496,40042071719578)⟩⟩
private theorem minor310Cell17Weight31Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1448012159/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (287207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (287207/300000:ℚ))
  have h0 : (((1448012159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (287207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight31Corner1 : MinorBoxPowers := ⟨⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(9870909887990,9871347622240),(9870909887990,9871347622240)⟩,⟨(61720338867955,61746891701139),(61756053412273,61782630056624)⟩⟩
private theorem minor310Cell17Weight31Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1448012159/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (287207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (287207/300000:ℚ))
  have h0 : (((1448012159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (287207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight31Corner2 : MinorBoxPowers := ⟨⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(7033681003928,7036802725320),(7033681003928,7036802725320)⟩,⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(9870909887990,9871347622240),(9870909887990,9871347622240)⟩,⟨(61720338867955,61746891701139),(61756053412273,61782630056624)⟩⟩
private theorem minor310Cell17Weight31Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1448012159/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (287207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (287207/300000:ℚ))
  have h0 : (((1448012159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (287207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight31Corner3 : MinorBoxPowers := ⟨⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(13720555559845,13726036388109),(13720555559845,13726036388109)⟩,⟨(8708953774715,8710472026243),(8708953774715,8710472026243)⟩,⟨(12626828488960,12636918357493),(12626828488960,12636918357493)⟩,⟨(87105858742986,87150427945963),(87156514827276,87201121930249)⟩⟩
private theorem minor310Cell17Weight31Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1448012159/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (287207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (287207/300000:ℚ))
  have h0 : (((1448012159/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (287207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight31 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(212407/300000:ℚ), (287207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1448012159/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(212407/300000:ℚ), (287207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight31Corner0Sound p hp) (minor310Cell17Weight31Corner1Sound p hp) (minor310Cell17Weight31Corner2Sound p hp) (minor310Cell17Weight31Corner3Sound p hp)


private theorem minor310Cell17Weight32First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (119093/300000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (119093/300000 : ℝ)
  have h2 : (⟨(119093/300000:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (119093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (535657831649/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1976461794887/312500000000:ℚ), (15848560532287/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) (right:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1976461794887/312500000000:ℚ), (63929899960797/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(577126844107/78125000000:ℚ), (14985168550811/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(533681955371/10000000000000:ℚ), (535657831649/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) (right:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1112193194993/5000000000000:ℚ), (55869111841/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8954683946507/1250000000000:ℚ), (72701456364069/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8954683946507/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight32Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((119093/300000 : ℝ)^p+(179/100 : ℝ)^p) (119093/300000 : ℝ) := by
  let v0 : ℝ := (119093/300000 : ℝ)
  have h0 : (⟨(119093/300000:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (119093/300000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(533681955371/10000000000000:ℚ), (535657831649/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) (right:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1976461794887/312500000000:ℚ), (15848560532287/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) (right:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12756091878351/2000000000000:ℚ), (63929899960797/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(74495576569569/10000000000000:ℚ), (14985168550811/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1112193194993/5000000000000:ℚ), (55869111841/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(72260812095929/10000000000000:ℚ), (72701456364069/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (72260812095929/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight32Data : MinorBoxPowers := ⟨⟨(533681955371,535657831649),(533681955371,535657831649)⟩,⟨(533681955371,535657831649),(533681955371,535657831649)⟩,⟨(63246777436384,63394242129148),(63246777436384,63394242129148)⟩,⟨(1146846028121,1155353794385),(1146846028121,1155353794385)⟩,⟨(229861218946021,230031575943346),(230773466184186,230944715450034)⟩⟩

private theorem minor310Cell17Weight32 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(50263103/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight32First p hp y hy)
  have boundY : minorWeight p (119093/300000 : ℝ) y (179/100 : ℝ)≤minorWeight p (119093/300000 : ℝ) (119093/300000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (119093/300000 : ℝ) y,minorWeight_swap p (119093/300000 : ℝ) (119093/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(119093/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (119093/300000:ℚ)) (RatInterval.point_contains (119093/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell17Weight32Data.range (RatInterval.point (119093/300000:ℚ)) (RatInterval.point (119093/300000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((50263103/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight33First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (119093/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (119093/300000 : ℝ)
  have h2 : (⟨(119093/300000:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (119093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1976461794887/312500000000:ℚ), (123712132207161/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) (right:=powerIntervalFromScaled (221/100:ℚ) (123320342728220,123712132207161)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1976461794887/312500000000:ℚ), (123712132207163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(577126844107/78125000000:ℚ), (36247654736699/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(533681955371/10000000000000:ℚ), (535657831649/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) (right:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1112193194993/5000000000000:ℚ), (55869111841/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(8954683946507/1250000000000:ℚ), (14276623255681/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (8954683946507/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight33Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((119093/300000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (119093/300000 : ℝ)
  have h0 : (⟨(119093/300000:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (119093/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(533681955371/10000000000000:ℚ), (535657831649/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) (right:=powerIntervalFromScaled (119093/300000:ℚ) (533681955371,535657831649)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(533681955371/10000000000000:ℚ), (535657831651/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(623340523873/10000000000000:ℚ), (125558195739/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1976461794887/312500000000:ℚ), (15848560532287/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) (right:=powerIntervalFromScaled (179/100:ℚ) (63246777436384,63394242129148)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(8237892761089/312500000000:ℚ), (132240389081403/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-263857437638933/10000000000000:ℚ), (-262984777376153/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-262984777376153/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight33Data : MinorBoxPowers := ⟨⟨(533681955371,535657831649),(533681955371,535657831649)⟩,⟨(63246777436384,63394242129148),(63246777436384,63394242129148)⟩,⟨(0,2),(0,2)⟩,⟨(6700331803919,6709495063169),(6700331803919,6709495063169)⟩,⟨(226657632538222,226824862916906),(227552852638867,227720955657620)⟩⟩

private theorem minor310Cell17Weight33 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(148009467/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (119093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight33First p hp y hy)
  have boundY : minorWeight p (119093/300000 : ℝ) y (0 : ℝ)≤minorWeight p (119093/300000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (119093/300000 : ℝ) y,minorWeight_swap p (119093/300000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(119093/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (119093/300000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight33Data.range (RatInterval.point (119093/300000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((148009467/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight34Corner0 : MinorBoxPowers := ⟨⟨(5593658866615,5597758280292),(5593658866615,5597758280292)⟩,⟨(5593658866615,5597758280292),(5593658866615,5597758280292)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(6509624199615,6519169086648),(6509624199615,6519169086648)⟩,⟨(137810763609415,137896226212672),(138139925780798,138225670442838)⟩⟩
private theorem minor310Cell17Weight34Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (405418547/10000000000 : ℝ)≤minorWeight p (249793/300000 : ℝ) (249793/300000 : ℝ) (450593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (249793/300000:ℚ))
    (RatInterval.point_contains (249793/300000:ℚ)) (RatInterval.point_contains (450593/300000:ℚ))
  have h0 : (((405418547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight34Corner0.range
    (RatInterval.point (249793/300000:ℚ)) (RatInterval.point (249793/300000:ℚ))
    (RatInterval.point (450593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight34Corner1 : MinorBoxPowers := ⟨⟨(5593658866615,5597758280292),(5593658866615,5597758280292)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(12984903423229,12996523985769),(12984903423229,12996523985769)⟩,⟨(319180217077670,319441552693529),(320021677860593,320283901724250)⟩⟩
private theorem minor310Cell17Weight34Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (405418547/10000000000 : ℝ)≤minorWeight p (249793/300000 : ℝ) (450593/300000 : ℝ) (450593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (249793/300000:ℚ))
    (RatInterval.point_contains (450593/300000:ℚ)) (RatInterval.point_contains (450593/300000:ℚ))
  have h0 : (((405418547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight34Corner1.range
    (RatInterval.point (249793/300000:ℚ)) (RatInterval.point (450593/300000:ℚ))
    (RatInterval.point (450593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight34Corner2 : MinorBoxPowers := ⟨⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(5593658866615,5597758280292),(5593658866615,5597758280292)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(12984903423229,12996523985769),(12984903423229,12996523985769)⟩,⟨(319180217077670,319441552693529),(320021677860593,320283901724250)⟩⟩
private theorem minor310Cell17Weight34Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (405418547/10000000000 : ℝ)≤minorWeight p (450593/300000 : ℝ) (249793/300000 : ℝ) (450593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (450593/300000:ℚ))
    (RatInterval.point_contains (249793/300000:ℚ)) (RatInterval.point_contains (450593/300000:ℚ))
  have h0 : (((405418547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight34Corner2.range
    (RatInterval.point (450593/300000:ℚ)) (RatInterval.point (249793/300000:ℚ))
    (RatInterval.point (450593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight34Corner3 : MinorBoxPowers := ⟨⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(36280141563793,36339222053372),(36280141563793,36339222053372)⟩,⟨(25863375327383,25947678473144),(25863375327383,25947678473144)⟩,⟨(557584654459362,558114763733070),(559114890611091,559646817191822)⟩⟩
private theorem minor310Cell17Weight34Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (405418547/10000000000 : ℝ)≤minorWeight p (450593/300000 : ℝ) (450593/300000 : ℝ) (450593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (450593/300000:ℚ))
    (RatInterval.point_contains (450593/300000:ℚ)) (RatInterval.point_contains (450593/300000:ℚ))
  have h0 : (((405418547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight34Corner3.range
    (RatInterval.point (450593/300000:ℚ)) (RatInterval.point (450593/300000:ℚ))
    (RatInterval.point (450593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight34 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(249793/300000:ℚ), (450593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(249793/300000:ℚ), (450593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(249793/300000:ℚ), (450593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (405418547/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(249793/300000:ℚ), (450593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight34Corner0Sound p hp) (minor310Cell17Weight34Corner1Sound p hp) (minor310Cell17Weight34Corner2Sound p hp) (minor310Cell17Weight34Corner3Sound p hp)


private def minor310Cell17Weight35Corner0 : MinorBoxPowers := ⟨⟨(3101238992567,3105821036353),(3101238992567,3105821036353)⟩,⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(5585532941565,5596646521404),(5585532941565,5596646521404)⟩,⟨(43959812957070,43975198300250),(44004346883358,44019758346341)⟩⟩
private theorem minor310Cell17Weight35Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (52881521/500000000 : ℝ)≤minorWeight p (207407/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (207407/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((52881521/500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight35Corner0.range
    (RatInterval.point (207407/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight35Corner1 : MinorBoxPowers := ⟨⟨(3101238992567,3105821036353),(3101238992567,3105821036353)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(7409935851804,7417520710307),(7409935851804,7417520710307)⟩,⟨(69964219787364,69996393078125),(70029455992787,70061674713918)⟩⟩
private theorem minor310Cell17Weight35Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (52881521/500000000 : ℝ)≤minorWeight p (207407/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (207407/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((52881521/500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight35Corner1.range
    (RatInterval.point (207407/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight35Corner2 : MinorBoxPowers := ⟨⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(8347126257186,8352274795624),(8347126257186,8352274795624)⟩,⟨(64288034321116,64316311340539),(64327036442501,64355339841018)⟩⟩
private theorem minor310Cell17Weight35Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (52881521/500000000 : ℝ)≤minorWeight p (292207/300000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (292207/300000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((52881521/500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight35Corner2.range
    (RatInterval.point (292207/300000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight35Corner3 : MinorBoxPowers := ⟨⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(11069695225124,11073548533283),(11069695225124,11073548533283)⟩,⟨(94064016387934,94113855128771),(94122451879258,94172335402888)⟩⟩
private theorem minor310Cell17Weight35Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (52881521/500000000 : ℝ)≤minorWeight p (292207/300000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (292207/300000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((52881521/500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight35Corner3.range
    (RatInterval.point (292207/300000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight35 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(207407/300000:ℚ), (292207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (52881521/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight35Corner0Sound p hp) (minor310Cell17Weight35Corner1Sound p hp) (minor310Cell17Weight35Corner2Sound p hp) (minor310Cell17Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell17Weight36Corner0 : MinorBoxPowers := ⟨⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(7410839088227,7418421785226),(7410839088227,7418421785226)⟩,⟨(39286020337177,39298725943183),(39308894184151,39321612596856)⟩⟩
private theorem minor310Cell17Weight36Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (27674511/200000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (292207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (292207/300000:ℚ))
  have h0 : (((27674511/200000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (292207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight36Corner1 : MinorBoxPowers := ⟨⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(9831441838460,9832012262925),(9831441838460,9832012262925)⟩,⟨(64288034321116,64316311340539),(64327036442501,64355339841018)⟩⟩
private theorem minor310Cell17Weight36Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (27674511/200000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (292207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (292207/300000:ℚ))
  have h0 : (((27674511/200000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (292207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight36Corner2 : MinorBoxPowers := ⟨⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(6666517692855,6669927378259),(6666517692855,6669927378259)⟩,⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(9831441838460,9832012262925),(9831441838460,9832012262925)⟩,⟨(64288034321116,64316311340539),(64327036442501,64355339841018)⟩⟩
private theorem minor310Cell17Weight36Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (27674511/200000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (292207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (292207/300000:ℚ))
  have h0 : (((27674511/200000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (292207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight36Corner3 : MinorBoxPowers := ⟨⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(14319329932958,14325822567797),(14319329932958,14325822567797)⟩,⟨(9199029518351,9199998043879),(9199029518351,9199998043879)⟩,⟨(13030866663689,13042686188747),(13030866663689,13042686188747)⟩,⟨(94064016387934,94113855128771),(94122451879258,94172335402888)⟩⟩
private theorem minor310Cell17Weight36Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (27674511/200000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (292207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (292207/300000:ℚ))
  have h0 : (((27674511/200000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (292207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight36 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(207407/300000:ℚ), (292207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (27674511/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(207407/300000:ℚ), (292207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight36Corner0Sound p hp) (minor310Cell17Weight36Corner1Sound p hp) (minor310Cell17Weight36Corner2Sound p hp) (minor310Cell17Weight36Corner3Sound p hp)


private theorem minor310Cell17Weight37First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (128593/300000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (128593/300000 : ℝ)
  have h2 : (⟨(128593/300000:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (128593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (341546913751/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(29974651050799/5000000000000:ℚ), (30042508079559/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) (right:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29974651050799/5000000000000:ℚ), (3038405499331/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35010392427333/5000000000000:ℚ), (71220224904319/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(680783067379/10000000000000:ℚ), (341546913751/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) (right:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(567500764967/2000000000000:ℚ), (2849867448339/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(67170917406327/10000000000000:ℚ), (17095680269871/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (67170917406327/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight37Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((128593/300000 : ℝ)^p+(44/25 : ℝ)^p) (128593/300000 : ℝ) := by
  let v0 : ℝ := (128593/300000 : ℝ)
  have h0 : (⟨(128593/300000:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (128593/300000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(680783067379/10000000000000:ℚ), (341546913751/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) (right:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(29974651050799/5000000000000:ℚ), (30042508079559/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) (right:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60630085168977/10000000000000:ℚ), (3038405499331/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14163187895473/2000000000000:ℚ), (71220224904319/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(567500764967/2000000000000:ℚ), (2849867448339/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(33983036014513/5000000000000:ℚ), (17095680269871/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (33983036014513/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight37Data : MinorBoxPowers := ⟨⟨(680783067379,683093827502),(680783067379,683093827502)⟩,⟨(680783067379,683093827502),(680783067379,683093827502)⟩,⟨(59949302101598,60085016159118),(59949302101598,60085016159118)⟩,⟨(1372881953963,1382217629340),(1372881953963,1382217629340)⟩,⟨(212072111603408,212225244629134),(212890358666587,213044276417521)⟩⟩

private theorem minor310Cell17Weight37 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(2607071/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight37First p hp y hy)
  have boundY : minorWeight p (128593/300000 : ℝ) y (44/25 : ℝ)≤minorWeight p (128593/300000 : ℝ) (128593/300000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (128593/300000 : ℝ) y,minorWeight_swap p (128593/300000 : ℝ) (128593/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(128593/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (128593/300000:ℚ)) (RatInterval.point_contains (128593/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell17Weight37Data.range (RatInterval.point (128593/300000:ℚ)) (RatInterval.point (128593/300000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((2607071/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight38First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (128593/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (128593/300000 : ℝ)
  have h2 : (⟨(128593/300000:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (128593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(29974651050799/5000000000000:ℚ), (2582359547027/200000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) (right:=powerIntervalFromScaled (56/25:ℚ) (128702126329267,129117977351350)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29974651050799/5000000000000:ℚ), (16139747168919/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(35010392427333/5000000000000:ℚ), (30265253891157/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(680783067379/10000000000000:ℚ), (341546913751/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) (right:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(567500764967/2000000000000:ℚ), (2849867448339/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(67170917406327/10000000000000:ℚ), (2969775312619/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (67170917406327/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight38Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((128593/300000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (128593/300000 : ℝ)
  have h0 : (⟨(128593/300000:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (128593/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(680783067379/10000000000000:ℚ), (341546913751/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) (right:=powerIntervalFromScaled (128593/300000:ℚ) (680783067379,683093827502)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(680783067379/10000000000000:ℚ), (42693364219/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(397577311349/5000000000000:ℚ), (160117193167/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(29974651050799/5000000000000:ℚ), (30042508079559/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) (right:=powerIntervalFromScaled (44/25:ℚ) (59949302101598,60085016159118)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(12493434557973/500000000000:ℚ), (250674687415841/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-249879532793143/10000000000000:ℚ), (-1992544841549/80000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-1992544841549/80000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight38Data : MinorBoxPowers := ⟨⟨(680783067379,683093827502),(680783067379,683093827502)⟩,⟨(59949302101598,60085016159118),(59949302101598,60085016159118)⟩,⟨(0,2),(0,2)⟩,⟨(7187162179376,7195268585011),(7187162179376,7195268585011)⟩,⟨(208120899504817,208270253753776),(208919543866265,209069660485766)⟩⟩

private theorem minor310Cell17Weight38 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(345725423/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (128593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight38First p hp y hy)
  have boundY : minorWeight p (128593/300000 : ℝ) y (0 : ℝ)≤minorWeight p (128593/300000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (128593/300000 : ℝ) y,minorWeight_swap p (128593/300000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(128593/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (128593/300000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight38Data.range (RatInterval.point (128593/300000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((345725423/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight39Corner0 : MinorBoxPowers := ⟨⟨(4658428351869,4662918037169),(4658428351869,4662918037169)⟩,⟨(4658428351869,4662918037169),(4658428351869,4662918037169)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(5686436939595,5697403133840),(5686436939595,5697403133840)⟩,⟨(146838758615929,146932023217670),(147235252078806,147328862400894)⟩⟩
private theorem minor310Cell17Weight39Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (171793519/5000000000 : ℝ)≤minorWeight p (235793/300000 : ℝ) (235793/300000 : ℝ) (464593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (235793/300000:ℚ))
    (RatInterval.point_contains (235793/300000:ℚ)) (RatInterval.point_contains (464593/300000:ℚ))
  have h0 : (((171793519/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight39Corner0.range
    (RatInterval.point (235793/300000:ℚ)) (RatInterval.point (235793/300000:ℚ))
    (RatInterval.point (464593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight39Corner1 : MinorBoxPowers := ⟨⟨(4658428351869,4662918037169),(4658428351869,4662918037169)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(12580610561832,12590505382666),(12580610561832,12590505382666)⟩,⟨(364793743033068,365103950932673),(365843631824768,366154981197055)⟩⟩
private theorem minor310Cell17Weight39Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (171793519/5000000000 : ℝ)≤minorWeight p (235793/300000 : ℝ) (464593/300000 : ℝ) (464593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (235793/300000:ℚ))
    (RatInterval.point_contains (464593/300000:ℚ)) (RatInterval.point_contains (464593/300000:ℚ))
  have h0 : (((171793519/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight39Corner1.range
    (RatInterval.point (235793/300000:ℚ)) (RatInterval.point (464593/300000:ℚ))
    (RatInterval.point (464593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight39Corner2 : MinorBoxPowers := ⟨⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(4658428351869,4662918037169),(4658428351869,4662918037169)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(12580610561832,12590505382666),(12580610561832,12590505382666)⟩,⟨(364793743033068,365103950932673),(365843631824768,366154981197055)⟩⟩
private theorem minor310Cell17Weight39Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (171793519/5000000000 : ℝ)≤minorWeight p (464593/300000 : ℝ) (235793/300000 : ℝ) (464593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (464593/300000:ℚ))
    (RatInterval.point_contains (235793/300000:ℚ)) (RatInterval.point_contains (464593/300000:ℚ))
  have h0 : (((171793519/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight39Corner2.range
    (RatInterval.point (464593/300000:ℚ)) (RatInterval.point (235793/300000:ℚ))
    (RatInterval.point (464593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight39Corner3 : MinorBoxPowers := ⟨⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(39972936929383,40042931477172),(39972936929383,40042931477172)⟩,⟨(27779631946440,27877004084417),(27779631946440,27877004084417)⟩,⟨(656472838834215,657122317548011),(658410177960805,659062032344903)⟩⟩
private theorem minor310Cell17Weight39Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (171793519/5000000000 : ℝ)≤minorWeight p (464593/300000 : ℝ) (464593/300000 : ℝ) (464593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (464593/300000:ℚ))
    (RatInterval.point_contains (464593/300000:ℚ)) (RatInterval.point_contains (464593/300000:ℚ))
  have h0 : (((171793519/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight39Corner3.range
    (RatInterval.point (464593/300000:ℚ)) (RatInterval.point (464593/300000:ℚ))
    (RatInterval.point (464593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight39 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(235793/300000:ℚ), (464593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(235793/300000:ℚ), (464593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(235793/300000:ℚ), (464593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (171793519/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(235793/300000:ℚ), (464593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight39Corner0Sound p hp) (minor310Cell17Weight39Corner1Sound p hp) (minor310Cell17Weight39Corner2Sound p hp) (minor310Cell17Weight39Corner3Sound p hp)


private def minor310Cell17Weight40Corner0 : MinorBoxPowers := ⟨⟨(2870243583643,2874764926848),(2870243583643,2874764926848)⟩,⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(5319772819808,5331244551681),(5319772819808,5331244551681)⟩,⟨(44056997948919,44072440306274),(44105472938429,44120943752891)⟩⟩
private theorem minor310Cell17Weight40Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (39625347/400000000 : ℝ)≤minorWeight p (67469/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (67469/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((39625347/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight40Corner0.range
    (RatInterval.point (67469/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight40Corner1 : MinorBoxPowers := ⟨⟨(2870243583643,2874764926848),(2870243583643,2874764926848)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(7314175182695,7321987066761),(7314175182695,7321987066761)⟩,⟨(73723868380912,73758682941989),(73798431047205,73833298457259)⟩⟩
private theorem minor310Cell17Weight40Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (39625347/400000000 : ℝ)≤minorWeight p (67469/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (67469/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((39625347/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight40Corner1.range
    (RatInterval.point (67469/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight40Corner2 : MinorBoxPowers := ⟨⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(8344915727396,8350070450499),(8344915727396,8350070450499)⟩,⟨(67078809751356,67108988234450),(67121129628606,67151337160172)⟩⟩
private theorem minor310Cell17Weight40Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (39625347/400000000 : ℝ)≤minorWeight p (99069/100000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (99069/100000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((39625347/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight40Corner2.range
    (RatInterval.point (99069/100000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight40Corner3 : MinorBoxPowers := ⟨⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(11468074152742,11473455273833),(11468074152742,11473455273833)⟩,⟨(101470253562671,101525834841824),(101537185455907,101592819229241)⟩⟩
private theorem minor310Cell17Weight40Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (39625347/400000000 : ℝ)≤minorWeight p (99069/100000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (99069/100000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((39625347/400000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight40Corner3.range
    (RatInterval.point (99069/100000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight40 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(67469/100000:ℚ), (99069/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (39625347/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight40Corner0Sound p hp) (minor310Cell17Weight40Corner1Sound p hp) (minor310Cell17Weight40Corner2Sound p hp) (minor310Cell17Weight40Corner3Sound p hp)


private def minor310Cell17Weight41Corner0 : MinorBoxPowers := ⟨⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(7118127386434,7126390674427),(7118127386434,7126390674427)⟩,⟨(38703359780330,38715740230956),(38725807542121,38738200481568)⟩⟩
private theorem minor310Cell17Weight41Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (264628927/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (99069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99069/100000:ℚ))
  have h0 : (((264628927/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight41Corner1 : MinorBoxPowers := ⟨⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(9786739479412,9787459540641),(9786739479412,9787459540641)⟩,⟨(67078809751356,67108988234450),(67121129628606,67151337160172)⟩⟩
private theorem minor310Cell17Weight41Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (264628927/2000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (99069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99069/100000:ℚ))
  have h0 : (((264628927/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight41Corner2 : MinorBoxPowers := ⟨⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(6312699159038,6316362237697),(6312699159038,6316362237697)⟩,⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(9786739479412,9787459540641),(9786739479412,9787459540641)⟩,⟨(67078809751356,67108988234450),(67121129628606,67151337160172)⟩⟩
private theorem minor310Cell17Weight41Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (264628927/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (99069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (99069/100000:ℚ))
  have h0 : (((264628927/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (99069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight41Corner3 : MinorBoxPowers := ⟨⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(14935744968654,14943312296953),(14935744968654,14943312296953)⟩,⟨(9707661755997,9708024969481),(9707661755997,9708024969481)⟩,⟨(13442199373579,13455824044458),(13442199373579,13455824044458)⟩,⟨(101470253562671,101525834841824),(101537185455907,101592819229241)⟩⟩
private theorem minor310Cell17Weight41Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (264628927/2000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (99069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (99069/100000:ℚ))
  have h0 : (((264628927/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (99069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight41 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(67469/100000:ℚ), (99069/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (264628927/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(67469/100000:ℚ), (99069/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight41Corner0Sound p hp) (minor310Cell17Weight41Corner1Sound p hp) (minor310Cell17Weight41Corner2Sound p hp) (minor310Cell17Weight41Corner3Sound p hp)


private theorem minor310Cell17Weight42First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (46031/100000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (46031/100000 : ℝ)
  have h2 : (⟨(46031/100000:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46031/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (214034462801/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28385729446253/5000000000000:ℚ), (56896066050341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) (right:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28385729446253/5000000000000:ℚ), (11550440780309/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66309063986447/10000000000000:ℚ), (67685582972611/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2667140669/31250000000:ℚ), (214034462801/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) (right:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(711465107737/2000000000000:ℚ), (446475889403/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62737256871223/10000000000000:ℚ), (32064128716963/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62737256871223/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight42Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((46031/100000 : ℝ)^p+(173/100 : ℝ)^p) (46031/100000 : ℝ) := by
  let v0 : ℝ := (46031/100000 : ℝ)
  have h0 : (⟨(46031/100000:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46031/100000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(2667140669/31250000000:ℚ), (214034462801/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) (right:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(28385729446253/5000000000000:ℚ), (56896066050341/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) (right:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28812471953293/5000000000000:ℚ), (11550440780309/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16826483620723/2500000000000:ℚ), (67685582972611/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(711465107737/2000000000000:ℚ), (446475889403/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(15933531841917/2500000000000:ℚ), (32064128716963/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (15933531841917/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight42Data : MinorBoxPowers := ⟨⟨(853485014080,856137851204),(853485014080,856137851204)⟩,⟨(853485014080,856137851204),(853485014080,856137851204)⟩,⟨(56771458892506,56896066050341),(56771458892506,56896066050341)⟩,⟨(1622520380270,1632622424471),(1622520380270,1632622424471)⟩,⟨(195832228178983,195969945029645),(196565560952856,196703967263349)⟩⟩

private theorem minor310Cell17Weight42 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(3334737/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight42First p hp y hy)
  have boundY : minorWeight p (46031/100000 : ℝ) y (173/100 : ℝ)≤minorWeight p (46031/100000 : ℝ) (46031/100000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (46031/100000 : ℝ) y,minorWeight_swap p (46031/100000 : ℝ) (46031/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(46031/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (46031/100000:ℚ)) (RatInterval.point_contains (46031/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell17Weight42Data.range (RatInterval.point (46031/100000:ℚ)) (RatInterval.point (46031/100000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((3334737/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight43First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (46031/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (46031/100000 : ℝ)
  have h2 : (⟨(46031/100000:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46031/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(28385729446253/5000000000000:ℚ), (134683383769489/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) (right:=powerIntervalFromScaled (227/100:ℚ) (134242464191921,134683383769489)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(28385729446253/5000000000000:ℚ), (134683383769491/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66309063986447/10000000000000:ℚ), (39462231444461/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2667140669/31250000000:ℚ), (214034462801/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) (right:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(711465107737/2000000000000:ℚ), (446475889403/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62737256871223/10000000000000:ℚ), (154291600239159/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62737256871223/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight43Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((46031/100000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (46031/100000 : ℝ)
  have h0 : (⟨(46031/100000:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (46031/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2667140669/31250000000:ℚ), (214034462801/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) (right:=powerIntervalFromScaled (46031/100000:ℚ) (853485014080,856137851204)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(2667140669/31250000000:ℚ), (428068925603/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(199374099289/2000000000000:ℚ), (501696780807/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(28385729446253/5000000000000:ℚ), (56896066050341/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) (right:=powerIntervalFromScaled (173/100:ℚ) (56771458892506,56896066050341)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(47324688132793/2000000000000:ℚ), (237370387562023/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-118186758532789/5000000000000:ℚ), (-235620047102351/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-235620047102351/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight43Data : MinorBoxPowers := ⟨⟨(853485014080,856137851204),(853485014080,856137851204)⟩,⟨(56771458892506,56896066050341),(56771458892506,56896066050341)⟩,⟨(0,2),(0,2)⟩,⟨(7657466634959,7664445265700),(7657466634959,7664445265700)⟩,⟨(191042207655360,191175437147577),(191753370961635,191887264902805)⟩⟩

private theorem minor310Cell17Weight43 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(401191201/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (46031/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight43First p hp y hy)
  have boundY : minorWeight p (46031/100000 : ℝ) y (0 : ℝ)≤minorWeight p (46031/100000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (46031/100000 : ℝ) y,minorWeight_swap p (46031/100000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(46031/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (46031/100000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight43Data.range (RatInterval.point (46031/100000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((401191201/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight44Corner0 : MinorBoxPowers := ⟨⟨(3836347274268,3840984965246),(3836347274268,3840984965246)⟩,⟨(3836347274268,3840984965246),(3836347274268,3840984965246)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(4926398108718,4938316175644),(4926398108718,4938316175644)⟩,⟨(158552421977030,158656004192012),(159025849714881,159129853343224)⟩⟩
private theorem minor310Cell17Weight44Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (72315303/2500000000 : ℝ)≤minorWeight p (73931/100000 : ℝ) (73931/100000 : ℝ) (159531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (73931/100000:ℚ))
    (RatInterval.point_contains (73931/100000:ℚ)) (RatInterval.point_contains (159531/100000:ℚ))
  have h0 : (((72315303/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight44Corner0.range
    (RatInterval.point (73931/100000:ℚ)) (RatInterval.point (73931/100000:ℚ))
    (RatInterval.point (159531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight44Corner1 : MinorBoxPowers := ⟨⟨(3836347274268,3840984965246),(3836347274268,3840984965246)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(12125858843267,12133866013322),(12125858843267,12133866013322)⟩,⟨(417534663594132,417903056593481),(418831152451973,419200996489895)⟩⟩
private theorem minor310Cell17Weight44Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (72315303/2500000000 : ℝ)≤minorWeight p (73931/100000 : ℝ) (159531/100000 : ℝ) (159531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (73931/100000:ℚ))
    (RatInterval.point_contains (159531/100000:ℚ)) (RatInterval.point_contains (159531/100000:ℚ))
  have h0 : (((72315303/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight44Corner1.range
    (RatInterval.point (73931/100000:ℚ)) (RatInterval.point (159531/100000:ℚ))
    (RatInterval.point (159531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight44Corner2 : MinorBoxPowers := ⟨⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(3836347274268,3840984965246),(3836347274268,3840984965246)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(12125858843267,12133866013322),(12125858843267,12133866013322)⟩,⟨(417534663594132,417903056593481),(418831152451973,419200996489895)⟩⟩
private theorem minor310Cell17Weight44Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (72315303/2500000000 : ℝ)≤minorWeight p (159531/100000 : ℝ) (73931/100000 : ℝ) (159531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (159531/100000:ℚ))
    (RatInterval.point_contains (73931/100000:ℚ)) (RatInterval.point_contains (159531/100000:ℚ))
  have h0 : (((72315303/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight44Corner2.range
    (RatInterval.point (159531/100000:ℚ)) (RatInterval.point (73931/100000:ℚ))
    (RatInterval.point (159531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight44Corner3 : MinorBoxPowers := ⟨⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(43915035410153,43997157343496),(43915035410153,43997157343496)⟩,⟨(29774612936310,29886075217639),(29774612936310,29886075217639)⟩,⟨(769161326584769,769951118531115),(771585545095553,772378400679833)⟩⟩
private theorem minor310Cell17Weight44Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (72315303/2500000000 : ℝ)≤minorWeight p (159531/100000 : ℝ) (159531/100000 : ℝ) (159531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (159531/100000:ℚ))
    (RatInterval.point_contains (159531/100000:ℚ)) (RatInterval.point_contains (159531/100000:ℚ))
  have h0 : (((72315303/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight44Corner3.range
    (RatInterval.point (159531/100000:ℚ)) (RatInterval.point (159531/100000:ℚ))
    (RatInterval.point (159531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight44 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(73931/100000:ℚ), (159531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(73931/100000:ℚ), (159531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(73931/100000:ℚ), (159531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (72315303/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(73931/100000:ℚ), (159531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight44Corner0Sound p hp) (minor310Cell17Weight44Corner1Sound p hp) (minor310Cell17Weight44Corner2Sound p hp) (minor310Cell17Weight44Corner3Sound p hp)


private def minor310Cell17Weight45Corner0 : MinorBoxPowers := ⟨⟨(2651315337161,2655757514119),(2651315337161,2655757514119)⟩,⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(5061249855001,5073026564320),(5061249855001,5073026564320)⟩,⟨(44286962737994,44302540207306),(44339491104002,44355099475144)⟩⟩
private theorem minor310Cell17Weight45Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (926275897/10000000000 : ℝ)≤minorWeight p (197407/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197407/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((926275897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight45Corner0.range
    (RatInterval.point (197407/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight45Corner1 : MinorBoxPowers := ⟨⟨(2651315337161,2655757514119),(2651315337161,2655757514119)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(7213012175764,7221059254770),(7213012175764,7221059254770)⟩,⟨(77748626205232,77786318498372),(77833345170911,77871098577431)⟩⟩
private theorem minor310Cell17Weight45Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (926275897/10000000000 : ℝ)≤minorWeight p (197407/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197407/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((926275897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight45Corner1.range
    (RatInterval.point (197407/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight45Corner2 : MinorBoxPowers := ⟨⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(8336999346194,8342176201554),(8336999346194,8342176201554)⟩,⟨(70101872305069,70134141473614),(70149776689493,70182079239418)⟩⟩
private theorem minor310Cell17Weight45Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (926275897/10000000000 : ℝ)≤minorWeight p (302207/300000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (302207/300000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((926275897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight45Corner2.range
    (RatInterval.point (302207/300000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight45Corner3 : MinorBoxPowers := ⟨⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(11874439824310,11881428405283),(11874439824310,11881428405283)⟩,⟨(109345262783829,109407090233986),(109424124590534,109486015286117)⟩⟩
private theorem minor310Cell17Weight45Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (926275897/10000000000 : ℝ)≤minorWeight p (302207/300000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (302207/300000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((926275897/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight45Corner3.range
    (RatInterval.point (302207/300000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight45 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197407/300000:ℚ), (302207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (926275897/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight45Corner0Sound p hp) (minor310Cell17Weight45Corner1Sound p hp) (minor310Cell17Weight45Corner2Sound p hp) (minor310Cell17Weight45Corner3Sound p hp)


private def minor310Cell17Weight46Corner0 : MinorBoxPowers := ⟨⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(6832158953554,6841047571854),(6832158953554,6841047571854)⟩,⟨(38254263301419,38266394546333),(38277702395335,38289846616002)⟩⟩
private theorem minor310Cell17Weight46Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (79124599/625000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (302207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (302207/300000:ℚ))
  have h0 : (((79124599/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (302207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight46Corner1 : MinorBoxPowers := ⟨⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(9736813461213,9737699823711),(9736813461213,9737699823711)⟩,⟨(70101872305069,70134141473614),(70149776689493,70182079239418)⟩⟩
private theorem minor310Cell17Weight46Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (79124599/625000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (302207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (302207/300000:ℚ))
  have h0 : (((79124599/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (302207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight46Corner2 : MinorBoxPowers := ⟨⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(5971959205108,5975842692923),(5971959205108,5975842692923)⟩,⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(9736813461213,9737699823711),(9736813461213,9737699823711)⟩,⟨(70101872305069,70134141473614),(70149776689493,70182079239418)⟩⟩
private theorem minor310Cell17Weight46Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (79124599/625000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (302207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (302207/300000:ℚ))
  have h0 : (((79124599/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (302207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight46Corner3 : MinorBoxPowers := ⟨⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(15570076925216,15578783775541),(15570076925216,15578783775541)⟩,⟨(10234923085032,10235223166668),(10234923085032,10235223166668)⟩,⟨(13860859299797,13876365731971),(13860859299797,13876365731971)⟩,⟨(109345262783829,109407090233986),(109424124590534,109486015286117)⟩⟩
private theorem minor310Cell17Weight46Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (79124599/625000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (302207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (302207/300000:ℚ))
  have h0 : (((79124599/625000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (302207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight46 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197407/300000:ℚ), (302207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (79124599/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197407/300000:ℚ), (302207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight46Corner0Sound p hp) (minor310Cell17Weight46Corner1Sound p hp) (minor310Cell17Weight46Corner2Sound p hp) (minor310Cell17Weight46Corner3Sound p hp)


private theorem minor310Cell17Weight47First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (147593/300000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (147593/300000 : ℝ)
  have h2 : (⟨(147593/300000:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (147593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (211402534421/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13427717372059/2500000000000:ℚ), (2152999703129/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) (right:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13427717372059/2500000000000:ℚ), (5488200525033/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62734295562259/10000000000000:ℚ), (64321710153387/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(263504466227/2500000000000:ℚ), (211402534421/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) (right:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(549143307617/1250000000000:ℚ), (4409856868023/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14581109673559/2500000000000:ℚ), (59928563692451/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14581109673559/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight47Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((147593/300000 : ℝ)^p+(17/10 : ℝ)^p) (147593/300000 : ℝ) := by
  let v0 : ℝ := (147593/300000 : ℝ)
  have h0 : (⟨(147593/300000:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (147593/300000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(263504466227/2500000000000:ℚ), (211402534421/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) (right:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(13427717372059/2500000000000:ℚ), (2152999703129/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) (right:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6845610919143/1250000000000:ℚ), (5488200525033/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7995673553559/1250000000000:ℚ), (64321710153387/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(549143307617/1250000000000:ℚ), (4409856868023/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(59555531560449/10000000000000:ℚ), (59928563692451/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (59555531560449/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight47Data : MinorBoxPowers := ⟨⟨(1054017864908,1057012672105),(1054017864908,1057012672105)⟩,⟨(1054017864908,1057012672105),(1054017864908,1057012672105)⟩,⟨(53710869488236,53824992578225),(53710869488236,53824992578225)⟩,⟨(1896347490404,1907139078510),(1896347490404,1907139078510)⟩,⟨(181065706583778,181189682010820),(181722447480432,181847028169439)⟩⟩

private theorem minor310Cell17Weight47 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(26332141/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight47First p hp y hy)
  have boundY : minorWeight p (147593/300000 : ℝ) y (17/10 : ℝ)≤minorWeight p (147593/300000 : ℝ) (147593/300000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (147593/300000 : ℝ) y,minorWeight_swap p (147593/300000 : ℝ) (147593/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(147593/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (147593/300000:ℚ)) (RatInterval.point_contains (147593/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell17Weight47Data.range (RatInterval.point (147593/300000:ℚ)) (RatInterval.point (147593/300000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((26332141/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell17Weight48First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (147593/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (147593/300000 : ℝ)
  have h2 : (⟨(147593/300000:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (147593/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(13427717372059/2500000000000:ℚ), (70205429432497/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) (right:=powerIntervalFromScaled (23/10:ℚ) (139943839325415,140410858864994)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13427717372059/2500000000000:ℚ), (35102714716249/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62734295562259/10000000000000:ℚ), (10285095411861/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(263504466227/2500000000000:ℚ), (211402534421/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) (right:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(549143307617/1250000000000:ℚ), (4409856868023/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14581109673559/2500000000000:ℚ), (4004209503221/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14581109673559/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight48Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((147593/300000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (147593/300000 : ℝ)
  have h0 : (⟨(147593/300000:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (147593/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(263504466227/2500000000000:ℚ), (211402534421/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) (right:=powerIntervalFromScaled (147593/300000:ℚ) (1054017864908,1057012672105)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(263504466227/2500000000000:ℚ), (1057012672107/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(307773216553/2500000000000:ℚ), (123881885171/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(13427717372059/2500000000000:ℚ), (2152999703129/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) (right:=powerIntervalFromScaled (17/10:ℚ) (53710869488236,53824992578225)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(223866904026967/10000000000000:ℚ), (44911573807271/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-223326776170143/10000000000000:ℚ), (-222628085175257/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-222628085175257/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight48Data : MinorBoxPowers := ⟨⟨(1054017864908,1057012672105),(1054017864908,1057012672105)⟩,⟨(53710869488236,53824992578225),(53710869488236,53824992578225)⟩,⟨(0,2),(0,2)⟩,⟨(8110452712019,8116251997723),(8110452712019,8116251997723)⟩,⟨(175344169588241,175462896026895),(175976233004635,176095537159806)⟩⟩

private theorem minor310Cell17Weight48 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(462875499/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (147593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight48First p hp y hy)
  have boundY : minorWeight p (147593/300000 : ℝ) y (0 : ℝ)≤minorWeight p (147593/300000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (147593/300000 : ℝ) y,minorWeight_swap p (147593/300000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(147593/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (147593/300000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight48Data.range (RatInterval.point (147593/300000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((462875499/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight49Corner0 : MinorBoxPowers := ⟨⟨(3119583659244,3124169571329),(3119583659244,3124169571329)⟩,⟨(3119583659244,3124169571329),(3119583659244,3124169571329)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(4228191409756,4240631766108),(4228191409756,4240631766108)⟩,⟨(173136151347861,173252863863529),(173698298474714,173815523093438)⟩⟩
private theorem minor310Cell17Weight49Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (242021489/10000000000 : ℝ)≤minorWeight p (207793/300000 : ℝ) (207793/300000 : ℝ) (492593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (207793/300000:ℚ))
    (RatInterval.point_contains (207793/300000:ℚ)) (RatInterval.point_contains (492593/300000:ℚ))
  have h0 : (((242021489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight49Corner0.range
    (RatInterval.point (207793/300000:ℚ)) (RatInterval.point (207793/300000:ℚ))
    (RatInterval.point (492593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight49Corner1 : MinorBoxPowers := ⟨⟨(3119583659244,3124169571329),(3119583659244,3124169571329)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(11621546259903,11627528745131),(11621546259903,11627528745131)⟩,⟨(478160314529766,478597532202771),(479747497953286,480186542964389)⟩⟩
private theorem minor310Cell17Weight49Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (242021489/10000000000 : ℝ)≤minorWeight p (207793/300000 : ℝ) (492593/300000 : ℝ) (492593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (207793/300000:ℚ))
    (RatInterval.point_contains (492593/300000:ℚ)) (RatInterval.point_contains (492593/300000:ℚ))
  have h0 : (((242021489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight49Corner1.range
    (RatInterval.point (207793/300000:ℚ)) (RatInterval.point (492593/300000:ℚ))
    (RatInterval.point (492593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight49Corner2 : MinorBoxPowers := ⟨⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(3119583659244,3124169571329),(3119583659244,3124169571329)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(11621546259903,11627528745131),(11621546259903,11627528745131)⟩,⟨(478160314529766,478597532202771),(479747497953286,480186542964389)⟩⟩
private theorem minor310Cell17Weight49Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (242021489/10000000000 : ℝ)≤minorWeight p (492593/300000 : ℝ) (207793/300000 : ℝ) (492593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (492593/300000:ℚ))
    (RatInterval.point_contains (207793/300000:ℚ)) (RatInterval.point_contains (492593/300000:ℚ))
  have h0 : (((242021489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight49Corner2.range
    (RatInterval.point (492593/300000:ℚ)) (RatInterval.point (207793/300000:ℚ))
    (RatInterval.point (492593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight49Corner3 : MinorBoxPowers := ⟨⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(48115233384258,48210769636973),(48115233384258,48210769636973)⟩,⟨(31849107614241,31975710561928),(31849107614241,31975710561928)⟩,⟨(897086383763699,898040183295643),(900088623851132,901046326870968)⟩⟩
private theorem minor310Cell17Weight49Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (242021489/10000000000 : ℝ)≤minorWeight p (492593/300000 : ℝ) (492593/300000 : ℝ) (492593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (492593/300000:ℚ))
    (RatInterval.point_contains (492593/300000:ℚ)) (RatInterval.point_contains (492593/300000:ℚ))
  have h0 : (((242021489/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight49Corner3.range
    (RatInterval.point (492593/300000:ℚ)) (RatInterval.point (492593/300000:ℚ))
    (RatInterval.point (492593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight49 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(207793/300000:ℚ), (492593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(207793/300000:ℚ), (492593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(207793/300000:ℚ), (492593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (242021489/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(207793/300000:ℚ), (492593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight49Corner0Sound p hp) (minor310Cell17Weight49Corner1Sound p hp) (minor310Cell17Weight49Corner2Sound p hp) (minor310Cell17Weight49Corner3Sound p hp)


private def minor310Cell17Weight50Corner0 : MinorBoxPowers := ⟨⟨(2444105643331,2448451892393),(2444105643331,2448451892393)⟩,⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(4809913832034,4821943883316),(4809913832034,4821943883316)⟩,⟨(44649505314649,44665296362681),(44706229506535,44722054034674)⟩⟩
private theorem minor310Cell17Weight50Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (864672381/10000000000 : ℝ)≤minorWeight p (192407/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (192407/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((864672381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight50Corner0.range
    (RatInterval.point (192407/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight50Corner1 : MinorBoxPowers := ⟨⟨(2444105643331,2448451892393),(2444105643331,2448451892393)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(7106483163648,7114772689162),(7106483163648,7114772689162)⟩,⟨(82050336953946,82091159439707),(82146110249348,82187003043342)⟩⟩
private theorem minor310Cell17Weight50Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (864672381/10000000000 : ℝ)≤minorWeight p (192407/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (192407/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((864672381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight50Corner1.range
    (RatInterval.point (192407/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight50Corner2 : MinorBoxPowers := ⟨⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(8323379499236,8328594372459),(8323379499236,8328594372459)⟩,⟨(73367582918995,73402145196433),(73424404682130,73459007167351)⟩⟩
private theorem minor310Cell17Weight50Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (864672381/10000000000 : ℝ)≤minorWeight p (307207/300000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (307207/300000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((864672381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight50Corner2.range
    (RatInterval.point (307207/300000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight50Corner3 : MinorBoxPowers := ⟨⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(12288831478378,12297508508790),(12288831478378,12297508508790)⟩,⟨(117711136492772,117779746308329),(117806785509840,117875473702641)⟩⟩
private theorem minor310Cell17Weight50Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (864672381/10000000000 : ℝ)≤minorWeight p (307207/300000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (307207/300000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((864672381/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight50Corner3.range
    (RatInterval.point (307207/300000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight50 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(192407/300000:ℚ), (307207/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (864672381/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight50Corner0Sound p hp) (minor310Cell17Weight50Corner1Sound p hp) (minor310Cell17Weight50Corner2Sound p hp) (minor310Cell17Weight50Corner3Sound p hp)


private def minor310Cell17Weight51Corner0 : MinorBoxPowers := ⟨⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(6552893331480,6562353281372),(6552893331480,6562353281372)⟩,⟨(37936068334999,37948023765770),(37962618624150,37974588700850)⟩⟩
private theorem minor310Cell17Weight51Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1212031509/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (307207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (307207/300000:ℚ))
  have h0 : (((1212031509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (307207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight51Corner1 : MinorBoxPowers := ⟨⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(9681675755436,9682744766999),(9681675755436,9682744766999)⟩,⟨(73367582918995,73402145196433),(73424404682130,73459007167351)⟩⟩
private theorem minor310Cell17Weight51Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1212031509/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (307207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (307207/300000:ℚ))
  have h0 : (((1212031509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (307207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight51Corner2 : MinorBoxPowers := ⟨⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(5644032426560,5648104903060),(5644032426560,5648104903060)⟩,⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(9681675755436,9682744766999),(9681675755436,9682744766999)⟩,⟨(73367582918995,73402145196433),(73424404682130,73459007167351)⟩⟩
private theorem minor310Cell17Weight51Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1212031509/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (307207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (307207/300000:ℚ))
  have h0 : (((1212031509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (307207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight51Corner3 : MinorBoxPowers := ⟨⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(16222602675005,16232515836657),(16222602675005,16232515836657)⟩,⟨(10781063720622,10782087509409),(10781063720622,10782087509409)⟩,⟨(14286878837956,14304344766778),(14286878837956,14304344766778)⟩,⟨(117711136492772,117779746308329),(117806785509840,117875473702641)⟩⟩
private theorem minor310Cell17Weight51Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (1212031509/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (307207/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (307207/300000:ℚ))
  have h0 : (((1212031509/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (307207/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight51 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(192407/300000:ℚ), (307207/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1212031509/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(192407/300000:ℚ), (307207/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight51Corner0Sound p hp) (minor310Cell17Weight51Corner1Sound p hp) (minor310Cell17Weight51Corner2Sound p hp) (minor310Cell17Weight51Corner3Sound p hp)


private theorem minor310Cell17Weight52First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (157093/300000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (157093/300000 : ℝ)
  have h2 : (⟨(157093/300000:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (157093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1287966934049/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(50765162487189/10000000000000:ℚ), (3179337729013/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) (right:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(50765162487189/10000000000000:ℚ), (52157370598257/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14823427446259/2500000000000:ℚ), (30564219170579/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(128463827039/1000000000000:ℚ), (1287966934049/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) (right:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1070874462197/2000000000000:ℚ), (5373398048853/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53920311736183/10000000000000:ℚ), (55774066030173/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53920311736183/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight52Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((157093/300000 : ℝ)^p+(167/100 : ℝ)^p) (157093/300000 : ℝ) := by
  let v0 : ℝ := (157093/300000 : ℝ)
  have h0 : (⟨(157093/300000:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (157093/300000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(128463827039/1000000000000:ℚ), (1287966934049/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) (right:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(50765162487189/10000000000000:ℚ), (3179337729013/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) (right:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52049800757579/10000000000000:ℚ), (52157370598257/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15198541821213/2500000000000:ℚ), (30564219170579/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1070874462197/2000000000000:ℚ), (5373398048853/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55420769235999/10000000000000:ℚ), (55774066030173/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55420769235999/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight52Data : MinorBoxPowers := ⟨⟨(1284638270390,1287966934049),(1284638270390,1287966934049)⟩,⟨(1284638270390,1287966934049),(1284638270390,1287966934049)⟩,⟨(50765162487189,50869403664208),(50765162487189,50869403664208)⟩,⟨(2194923542037,2206312939345),(2194923542037,2206312939345)⟩,⟨(167699087439977,167810869410031),(168286831324193,168399144297366)⟩⟩

private theorem minor310Cell17Weight52 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(65781901/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight52First p hp y hy)
  have boundY : minorWeight p (157093/300000 : ℝ) y (167/100 : ℝ)≤minorWeight p (157093/300000 : ℝ) (157093/300000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (157093/300000 : ℝ) y,minorWeight_swap p (157093/300000 : ℝ) (157093/300000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(157093/300000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (157093/300000:ℚ)) (RatInterval.point_contains (157093/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell17Weight52Data.range (RatInterval.point (157093/300000:ℚ)) (RatInterval.point (157093/300000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((65781901/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight53First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (157093/300000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (157093/300000 : ℝ)
  have h2 : (⟨(157093/300000:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (157093/300000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(50765162487189/10000000000000:ℚ), (146302915747699/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) (right:=powerIntervalFromScaled (233/100:ℚ) (145808740258324,146302915747699)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(50765162487189/10000000000000:ℚ), (146302915747701/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14823427446259/2500000000000:ℚ), (85733508628153/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(128463827039/1000000000000:ℚ), (1287966934049/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) (right:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1070874462197/2000000000000:ℚ), (5373398048853/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53920311736183/10000000000000:ℚ), (166112644945321/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53920311736183/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight53Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((157093/300000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (157093/300000 : ℝ)
  have h0 : (⟨(157093/300000:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (157093/300000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(128463827039/1000000000000:ℚ), (1287966934049/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) (right:=powerIntervalFromScaled (157093/300000:ℚ) (1284638270390,1287966934049)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(128463827039/1000000000000:ℚ), (1287966934051/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(300091499963/2000000000000:ℚ), (377374311677/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(50765162487189/10000000000000:ℚ), (3179337729013/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) (right:=powerIntervalFromScaled (167/100:ℚ) (50765162487189,50869403664208)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(211589197246603/10000000000000:ℚ), (53056788021769/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-210726694587261/10000000000000:ℚ), (-42015939999979/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-42015939999979/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight53Data : MinorBoxPowers := ⟨⟨(1284638270390,1287966934049),(1284638270390,1287966934049)⟩,⟨(50765162487189,50869403664208),(50765162487189,50869403664208)⟩,⟨(0,2),(0,2)⟩,⟨(8545419797722,8550005503956),(8545419797722,8550005503956)⟩,⟨(160951770793124,161057492172416),(161512437541585,161618660013281)⟩⟩

private theorem minor310Cell17Weight53 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(265607687/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (157093/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight53First p hp y hy)
  have boundY : minorWeight p (157093/300000 : ℝ) y (0 : ℝ)≤minorWeight p (157093/300000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (157093/300000 : ℝ) y,minorWeight_swap p (157093/300000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(157093/300000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (157093/300000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight53Data.range (RatInterval.point (157093/300000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((265607687/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight54Corner0 : MinorBoxPowers := ⟨⟨(2500390201433,2504764624512),(2500390201433,2504764624512)⟩,⟨(2500390201433,2504764624512),(2500390201433,2504764624512)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(3590444782936,3603018711125),(3590444782936,3603018711125)⟩,⟨(190808891689637,190941903328081),(191473876567832,191607509299278)⟩⟩
private theorem minor310Cell17Weight54Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (187385389/10000000000 : ℝ)≤minorWeight p (193793/300000 : ℝ) (193793/300000 : ℝ) (506593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (193793/300000:ℚ))
    (RatInterval.point_contains (193793/300000:ℚ)) (RatInterval.point_contains (506593/300000:ℚ))
  have h0 : (((187385389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight54Corner0.range
    (RatInterval.point (193793/300000:ℚ)) (RatInterval.point (193793/300000:ℚ))
    (RatInterval.point (506593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight54Corner1 : MinorBoxPowers := ⟨⟨(2500390201433,2504764624512),(2500390201433,2504764624512)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(11068724059648,11072573702829),(11068724059648,11072573702829)⟩,⟨(547480777851823,547998912840721),(549409262995680,549929680084688)⟩⟩
private theorem minor310Cell17Weight54Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (187385389/10000000000 : ℝ)≤minorWeight p (193793/300000 : ℝ) (506593/300000 : ℝ) (506593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (193793/300000:ℚ))
    (RatInterval.point_contains (506593/300000:ℚ)) (RatInterval.point_contains (506593/300000:ℚ))
  have h0 : (((187385389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight54Corner1.range
    (RatInterval.point (193793/300000:ℚ)) (RatInterval.point (506593/300000:ℚ))
    (RatInterval.point (506593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight54Corner2 : MinorBoxPowers := ⟨⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(2500390201433,2504764624512),(2500390201433,2504764624512)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(11068724059648,11072573702829),(11068724059648,11072573702829)⟩,⟨(547480777851823,547998912840721),(549409262995680,549929680084688)⟩⟩
private theorem minor310Cell17Weight54Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (187385389/10000000000 : ℝ)≤minorWeight p (506593/300000 : ℝ) (193793/300000 : ℝ) (506593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (506593/300000:ℚ))
    (RatInterval.point_contains (193793/300000:ℚ)) (RatInterval.point_contains (506593/300000:ℚ))
  have h0 : (((187385389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight54Corner2.range
    (RatInterval.point (506593/300000:ℚ)) (RatInterval.point (193793/300000:ℚ))
    (RatInterval.point (506593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight54Corner3 : MinorBoxPowers := ⟨⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(52582370576060,52692683094417),(52582370576060,52692683094417)⟩,⟨(34003890107599,34146713239310),(34003890107599,34146713239310)⟩,⟨(1041785830180434,1042930333491535),(1045469708748177,1046619132250271)⟩⟩
private theorem minor310Cell17Weight54Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (187385389/10000000000 : ℝ)≤minorWeight p (506593/300000 : ℝ) (506593/300000 : ℝ) (506593/300000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (506593/300000:ℚ))
    (RatInterval.point_contains (506593/300000:ℚ)) (RatInterval.point_contains (506593/300000:ℚ))
  have h0 : (((187385389/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight54Corner3.range
    (RatInterval.point (506593/300000:ℚ)) (RatInterval.point (506593/300000:ℚ))
    (RatInterval.point (506593/300000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight54 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(193793/300000:ℚ), (506593/300000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(193793/300000:ℚ), (506593/300000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(193793/300000:ℚ), (506593/300000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (187385389/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(193793/300000:ℚ), (506593/300000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight54Corner0Sound p hp) (minor310Cell17Weight54Corner1Sound p hp) (minor310Cell17Weight54Corner2Sound p hp) (minor310Cell17Weight54Corner3Sound p hp)


private def minor310Cell17Weight55Corner0 : MinorBoxPowers := ⟨⟨(2248267408049,2252502629177),(2248267408049,2252502629177)⟩,⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(4565713880633,4577947190120),(4565713880633,4577947190120)⟩,⟨(45144896218311,45160980232146),(45205988947800,45222109180166)⟩⟩
private theorem minor310Cell17Weight55Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (805894241/10000000000 : ℝ)≤minorWeight p (62469/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (62469/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((805894241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight55Corner0.range
    (RatInterval.point (62469/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight55Corner1 : MinorBoxPowers := ⟨⟨(2248267408049,2252502629177),(2248267408049,2252502629177)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(6994627156033,7003165397286),(6994627156033,7003165397286)⟩,⟨(86641263434146,86685485360533),(86749060686379,86793363136883)⟩⟩
private theorem minor310Cell17Weight55Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (805894241/10000000000 : ℝ)≤minorWeight p (62469/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (62469/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((805894241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight55Corner1.range
    (RatInterval.point (62469/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight55Corner2 : MinorBoxPowers := ⟨⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(8304060297992,8309328967879),(8304060297992,8309328967879)⟩,⟨(76888695381274,76925768589167),(76955179858269,76992300849161)⟩⟩
private theorem minor310Cell17Weight55Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (805894241/10000000000 : ℝ)≤minorWeight p (104069/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (104069/100000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((805894241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight55Corner2.range
    (RatInterval.point (104069/100000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight55Corner3 : MinorBoxPowers := ⟨⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(12711287982547,12721735786393),(12711287982547,12721735786393)⟩,⟨(126592950388266,126668914668672),(126707236943210,126783296840490)⟩⟩
private theorem minor310Cell17Weight55Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (805894241/10000000000 : ℝ)≤minorWeight p (104069/100000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (104069/100000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((805894241/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight55Corner3.range
    (RatInterval.point (104069/100000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight55 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(62469/100000:ℚ), (104069/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (805894241/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight55Corner0Sound p hp) (minor310Cell17Weight55Corner1Sound p hp) (minor310Cell17Weight55Corner2Sound p hp) (minor310Cell17Weight55Corner3Sound p hp)


private def minor310Cell17Weight56Corner0 : MinorBoxPowers := ⟨⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(6280289590948,6290268144786),(6280289590948,6290268144786)⟩,⟨(37748059168754,37759911013976),(37777749192666,37789617381212)⟩⟩
private theorem minor310Cell17Weight56Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (36283097/312500000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (104069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104069/100000:ℚ))
  have h0 : (((36283097/312500000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight56Corner1 : MinorBoxPowers := ⟨⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(9621339678539,9622607335071),(9621339678539,9622607335071)⟩,⟨(76888695381274,76925768589167),(76955179858269,76992300849161)⟩⟩
private theorem minor310Cell17Weight56Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (36283097/312500000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (104069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104069/100000:ℚ))
  have h0 : (((36283097/312500000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight56Corner2 : MinorBoxPowers := ⟨⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(5328654223318,5332885808353),(5328654223318,5332885808353)⟩,⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(9621339678539,9622607335071),(9621339678539,9622607335071)⟩,⟨(76888695381274,76925768589167),(76955179858269,76992300849161)⟩⟩
private theorem minor310Cell17Weight56Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (36283097/312500000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (104069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (104069/100000:ℚ))
  have h0 : (((36283097/312500000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (104069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight56Corner3 : MinorBoxPowers := ⟨⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(16893599697791,16904787939688),(16893599697791,16904787939688)⟩,⟨(11346819239982,11348629608489),(11346819239982,11348629608489)⟩,⟨(14720290104278,14739794378794),(14720290104278,14739794378794)⟩,⟨(126592950388266,126668914668672),(126707236943210,126783296840490)⟩⟩
private theorem minor310Cell17Weight56Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (36283097/312500000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (104069/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (104069/100000:ℚ))
  have h0 : (((36283097/312500000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (104069/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight56 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(62469/100000:ℚ), (104069/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (36283097/312500000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(62469/100000:ℚ), (104069/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight56Corner0Sound p hp) (minor310Cell17Weight56Corner1Sound p hp) (minor310Cell17Weight56Corner2Sound p hp) (minor310Cell17Weight56Corner3Sound p hp)


private theorem minor310Cell17Weight57First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (55531/100000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (55531/100000 : ℝ)
  have h2 : (⟨(55531/100000:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55531/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (96954609897/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2995748344281/625000000000:ℚ), (48026914480037/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) (right:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2995748344281/625000000000:ℚ), (49578188238389/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55984545057923/10000000000000:ℚ), (1815801144231/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(773814016849/5000000000000:ℚ), (96954609897/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) (right:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6450513644453/10000000000000:ℚ), (1294382823969/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24756315469039/5000000000000:ℚ), (51655122970939/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24756315469039/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight57Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((55531/100000 : ℝ)^p+(41/25 : ℝ)^p) (55531/100000 : ℝ) := by
  let v0 : ℝ := (55531/100000 : ℝ)
  have h0 : (⟨(55531/100000:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55531/100000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(773814016849/5000000000000:ℚ), (96954609897/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) (right:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2995748344281/625000000000:ℚ), (48026914480037/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) (right:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24739800771097/5000000000000:ℚ), (49578188238389/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(28896087300641/5000000000000:ℚ), (1815801144231/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6450513644453/10000000000000:ℚ), (1294382823969/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(51320260481437/10000000000000:ℚ), (51655122970939/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (51320260481437/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell17Weight57Data : MinorBoxPowers := ⟨⟨(1547628033698,1551273758352),(1547628033698,1551273758352)⟩,⟨(1547628033698,1551273758352),(1547628033698,1551273758352)⟩,⟨(47931973508496,48026914480037),(47931973508496,48026914480037)⟩,⟨(2518785581917,2530666491776),(2518785581917,2530666491776)⟩,⟨(155661651688786,155762668026929),(156187301481675,156288783454147)⟩⟩

private theorem minor310Cell17Weight57 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(8128741/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight57First p hp y hy)
  have boundY : minorWeight p (55531/100000 : ℝ) y (41/25 : ℝ)≤minorWeight p (55531/100000 : ℝ) (55531/100000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (55531/100000 : ℝ) y,minorWeight_swap p (55531/100000 : ℝ) (55531/100000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(55531/100000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell17Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (55531/100000:ℚ)) (RatInterval.point_contains (55531/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell17Weight57Data.range (RatInterval.point (55531/100000:ℚ)) (RatInterval.point (55531/100000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((8128741/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell17Weight58First (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (55531/100000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (55531/100000 : ℝ)
  have h2 : (⟨(55531/100000:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55531/100000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2995748344281/625000000000:ℚ), (30472414634431/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) (right:=powerIntervalFromScaled (59/25:ℚ) (151839660978598,152362073172155)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2995748344281/625000000000:ℚ), (152362073172157/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55984545057923/10000000000000:ℚ), (178568349757769/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(773814016849/5000000000000:ℚ), (96954609897/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) (right:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6450513644453/10000000000000:ℚ), (1294382823969/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24756315469039/5000000000000:ℚ), (43029459028329/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24756315469039/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell17Weight58Second (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((55531/100000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (55531/100000 : ℝ)
  have h0 : (⟨(55531/100000:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (55531/100000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(146/125:ℚ), (293/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(521/125:ℚ), (1043/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(773814016849/5000000000000:ℚ), (96954609897/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) (right:=powerIntervalFromScaled (55531/100000:ℚ) (1547628033698,1551273758352)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(773814016849/5000000000000:ℚ), (775636879177/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1807629543359/10000000000000:ℚ), (1818092844791/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2995748344281/625000000000:ℚ), (48026914480037/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) (right:=powerIntervalFromScaled (41/25:ℚ) (47931973508496,48026914480037)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(199780465583411/10000000000000:ℚ), (40073657442143/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-49640164416839/2500000000000:ℚ), (-9898118636931/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-9898118636931/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell17Weight58Data : MinorBoxPowers := ⟨⟨(1547628033698,1551273758352),(1547628033698,1551273758352)⟩,⟨(47931973508496,48026914480037),(47931973508496,48026914480037)⟩,⟨(0,2),(0,2)⟩,⟨(8961745144773,8965098630512),(8961745144773,8965098630512)⟩,⟨(147792433399350,147886529979365),(148288763817358,148383293968570)⟩⟩

private theorem minor310Cell17Weight58 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(606600651/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (55531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell17Weight58First p hp y hy)
  have boundY : minorWeight p (55531/100000 : ℝ) y (0 : ℝ)≤minorWeight p (55531/100000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (55531/100000 : ℝ) y,minorWeight_swap p (55531/100000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(55531/100000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell17Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell17Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (55531/100000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell17Weight58Data.range (RatInterval.point (55531/100000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((606600651/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell17Weight59Corner0 : MinorBoxPowers := ⟨⟨(1971108973970,1975149754332),(1971108973970,1975149754332)⟩,⟨(1971108973970,1975149754332),(1971108973970,1975149754332)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(3011724022449,3024084769033),(3011724022449,3024084769033)⟩,⟨(211819779328311,211972670509812),(212604230703636,212757873963931)⟩⟩
private theorem minor310Cell17Weight59Corner0Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (141556407/10000000000 : ℝ)≤minorWeight p (59931/100000 : ℝ) (59931/100000 : ℝ) (173531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (59931/100000:ℚ))
    (RatInterval.point_contains (59931/100000:ℚ)) (RatInterval.point_contains (173531/100000:ℚ))
  have h0 : (((141556407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight59Corner0.range
    (RatInterval.point (59931/100000:ℚ)) (RatInterval.point (59931/100000:ℚ))
    (RatInterval.point (173531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight59Corner1 : MinorBoxPowers := ⟨⟨(1971108973970,1975149754332),(1971108973970,1975149754332)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(10468619082065,10470261100098),(10468619082065,10470261100098)⟩,⟨(626358888252396,626971616097887),(628686418539496,629301974878069)⟩⟩
private theorem minor310Cell17Weight59Corner1Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (141556407/10000000000 : ℝ)≤minorWeight p (59931/100000 : ℝ) (173531/100000 : ℝ) (173531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (59931/100000:ℚ))
    (RatInterval.point_contains (173531/100000:ℚ)) (RatInterval.point_contains (173531/100000:ℚ))
  have h0 : (((141556407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight59Corner1.range
    (RatInterval.point (59931/100000:ℚ)) (RatInterval.point (173531/100000:ℚ))
    (RatInterval.point (173531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight59Corner2 : MinorBoxPowers := ⟨⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(1971108973970,1975149754332),(1971108973970,1975149754332)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(10468619082065,10470261100098),(10468619082065,10470261100098)⟩,⟨(626358888252396,626971616097887),(628686418539496,629301974878069)⟩⟩
private theorem minor310Cell17Weight59Corner2Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (141556407/10000000000 : ℝ)≤minorWeight p (173531/100000 : ℝ) (59931/100000 : ℝ) (173531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (173531/100000:ℚ))
    (RatInterval.point_contains (59931/100000:ℚ)) (RatInterval.point_contains (173531/100000:ℚ))
  have h0 : (((141556407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight59Corner2.range
    (RatInterval.point (173531/100000:ℚ)) (RatInterval.point (59931/100000:ℚ))
    (RatInterval.point (173531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell17Weight59Corner3 : MinorBoxPowers := ⟨⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(57325329028153,57451856148560),(57325329028153,57451856148560)⟩,⟨(36239720065954,36399871531059),(36239720065954,36399871531059)⟩,⟨(1204903027247102,1206268197363881),(1209385809102521,1210757120834838)⟩⟩
private theorem minor310Cell17Weight59Corner3Sound (p : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p) :
    (141556407/10000000000 : ℝ)≤minorWeight p (173531/100000 : ℝ) (173531/100000 : ℝ) (173531/100000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell17Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (173531/100000:ℚ))
    (RatInterval.point_contains (173531/100000:ℚ)) (RatInterval.point_contains (173531/100000:ℚ))
  have h0 : (((141556407/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell17Weight59Corner3.range
    (RatInterval.point (173531/100000:ℚ)) (RatInterval.point (173531/100000:ℚ))
    (RatInterval.point (173531/100000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell17Weight59 (p x y z : ℝ) (hp : (⟨(396/125:ℚ), (793/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(59931/100000:ℚ), (173531/100000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(59931/100000:ℚ), (173531/100000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(59931/100000:ℚ), (173531/100000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (141556407/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(396/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(59931/100000:ℚ), (173531/100000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell17Weight59Corner0Sound p hp) (minor310Cell17Weight59Corner1Sound p hp) (minor310Cell17Weight59Corner2Sound p hp) (minor310Cell17Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((242407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((257207/300000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (315775271/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((242407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((257207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (241182537/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((38293/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62093/300000 : ℚ) : ℝ))) (hy : (((38293/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((62093/300000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6754089/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((38293/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62093/300000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((38293/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((62093/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(38293/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(93963527/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((333793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((366593/300000 : ℚ) : ℝ))) (hy : (((333793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((366593/300000 : ℚ) : ℝ))) (hz : (((333793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((366593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (53724057/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((237407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((262207/300000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (750766661/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((237407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((262207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (458987749/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((28793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71593/300000 : ℚ) : ℝ))) (hy : (((28793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((71593/300000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2040989/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((28793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71593/300000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((28793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((71593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(28793/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(118208641/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((319793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((380593/300000 : ℚ) : ℝ))) (hy : (((319793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((380593/300000 : ℚ) : ℝ))) (hz : (((319793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((380593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (767942469/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((77469/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((89069/100000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (284865099/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((77469/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((89069/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1748306723/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((6431/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27031/100000 : ℚ) : ℝ))) (hy : (((6431/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27031/100000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14800337/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((6431/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27031/100000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((6431/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27031/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(6431/100000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(29147321/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((101931/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((131531/100000 : ℚ) : ℝ))) (hy : (((101931/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((131531/100000 : ℚ) : ℝ))) (hz : (((101931/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((131531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (688870261/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((227407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((272207/300000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (134782057/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((227407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((272207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1666080419/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((9793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90593/300000 : ℚ) : ℝ))) (hy : (((9793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((90593/300000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10395777/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((9793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((90593/300000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((9793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((90593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(9793/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(176889253/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((291793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((408593/300000 : ℚ) : ℝ))) (hy : (((291793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((408593/300000 : ℚ) : ℝ))) (hz : (((291793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((408593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (124057111/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((222407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((277207/300000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (636256297/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((222407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((277207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (794432419/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((293/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100093/300000 : ℚ) : ℝ))) (hy : (((293/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((100093/300000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14234747/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((293/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((100093/300000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((293/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((100093/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(293/300000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(53010919/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((277793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((422593/300000 : ℚ) : ℝ))) (hy : (((277793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((422593/300000 : ℚ) : ℝ))) (hz : (((277793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((422593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (55157561/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((72469/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((94069/100000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (119882251/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((72469/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((94069/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1516288507/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36531/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36531/100000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(38167551/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36531/100000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(251609131/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((87931/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145531/100000 : ℚ) : ℝ))) (hy : (((87931/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((145531/100000 : ℚ) : ℝ))) (hz : (((87931/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (18994769/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((212407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((287207/300000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1127100607/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((212407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((287207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1448012159/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((119093/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((119093/300000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(50263103/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((119093/300000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((119093/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(148009467/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((249793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((450593/300000 : ℚ) : ℝ))) (hy : (((249793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((450593/300000 : ℚ) : ℝ))) (hz : (((249793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((450593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (405418547/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((207407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((292207/300000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (52881521/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((207407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((292207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (27674511/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((128593/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((128593/300000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2607071/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((128593/300000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((128593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(345725423/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((235793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((464593/300000 : ℚ) : ℝ))) (hy : (((235793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((464593/300000 : ℚ) : ℝ))) (hz : (((235793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((464593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (171793519/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((67469/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((99069/100000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (39625347/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((67469/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((99069/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (264628927/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46031/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((46031/100000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3334737/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46031/100000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46031/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(401191201/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((73931/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((159531/100000 : ℚ) : ℝ))) (hy : (((73931/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((159531/100000 : ℚ) : ℝ))) (hz : (((73931/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((159531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (72315303/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((197407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((302207/300000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (926275897/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((197407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((302207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (79124599/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((147593/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((147593/300000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26332141/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((147593/300000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((147593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(462875499/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((207793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((492593/300000 : ℚ) : ℝ))) (hy : (((207793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((492593/300000 : ℚ) : ℝ))) (hz : (((207793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((492593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (242021489/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((192407/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((307207/300000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (864672381/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((192407/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((307207/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1212031509/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((157093/300000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((157093/300000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(65781901/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((157093/300000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((157093/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(265607687/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((193793/300000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((506593/300000 : ℚ) : ℝ))) (hy : (((193793/300000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((506593/300000 : ℚ) : ℝ))) (hz : (((193793/300000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((506593/300000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (187385389/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((62469/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((104069/100000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (805894241/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((62469/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((104069/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (36283097/312500000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55531/100000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((55531/100000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8128741/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((55531/100000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((55531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(606600651/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((396/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((793/250 : ℚ) : ℝ)))
    (hx : (((59931/100000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((173531/100000 : ℚ) : ℝ))) (hy : (((59931/100000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((173531/100000 : ℚ) : ℝ))) (hz : (((59931/100000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((173531/100000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (141556407/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell17Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell17Weight59⟩

#print axioms solution
