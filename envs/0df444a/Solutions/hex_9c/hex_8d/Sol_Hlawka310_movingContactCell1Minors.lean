-- Prove2me | solution 1 for Hlawka310.movingContactCell1Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T08:20:09.967424+00:00
-- url     : https://prove2.me/submissions/1a255f02-9656-4a73-a447-aa8f00a68a7d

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

private def minor310Cell1Weight0Corner0 : MinorBoxPowers := ⟨⟨(5440932906751,5445196532382),(5440932906751,5445196532382)⟩,⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(7915804689221,7922486610585),(7915804689221,7922486610585)⟩,⟨(47953661874413,47972242615632),(47970934311533,47989526016141)⟩⟩
private theorem minor310Cell1Weight0Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1601047981/10000000000 : ℝ)≤minorWeight p (123323/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (123323/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1601047981/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight0Corner0.range
    (RatInterval.point (123323/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight0Corner1 : MinorBoxPowers := ⟨⟨(5440932906751,5445196532382),(5440932906751,5445196532382)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(8183368376792,8189293307224),(8183368376792,8189293307224)⟩,⟨(50935480932441,50955976663780),(50953331388488,50973838716357)⟩⟩
private theorem minor310Cell1Weight0Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1601047981/10000000000 : ℝ)≤minorWeight p (123323/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (123323/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1601047981/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight0Corner1.range
    (RatInterval.point (123323/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight0Corner2 : MinorBoxPowers := ⟨⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(8443767200712,8448925159536),(8443767200712,8448925159536)⟩,⟨(51417201599837,51438010821156),(51432774275356,51453593649604)⟩⟩
private theorem minor310Cell1Weight0Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1601047981/10000000000 : ℝ)≤minorWeight p (130723/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130723/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1601047981/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight0Corner2.range
    (RatInterval.point (130723/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight0Corner3 : MinorBoxPowers := ⟨⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(8729176654066,8733460801281),(8729176654066,8733460801281)⟩,⟨(54482705021414,54505534907718),(54498802426389,54521643038235)⟩⟩
private theorem minor310Cell1Weight0Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1601047981/10000000000 : ℝ)≤minorWeight p (130723/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130723/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1601047981/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight0Corner3.range
    (RatInterval.point (130723/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight0 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(123323/150000:ℚ), (130723/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1601047981/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight0Corner0Sound p hp) (minor310Cell1Weight0Corner1Sound p hp) (minor310Cell1Weight0Corner2Sound p hp) (minor310Cell1Weight0Corner3Sound p hp)


private def minor310Cell1Weight1Corner0 : MinorBoxPowers := ⟨⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(9670628204314,9671797541984),(9670628204314,9671797541984)⟩,⟨(48423817255241,48442696966811),(48438868267849,48457757569016)⟩⟩
private theorem minor310Cell1Weight1Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (947715733/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (130723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130723/150000:ℚ))
  have h0 : (((947715733/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight1Corner1 : MinorBoxPowers := ⟨⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(9997507030290,9997516029066),(9997507030290,9997516029066)⟩,⟨(51417201599837,51438010821156),(51432774275356,51453593649604)⟩⟩
private theorem minor310Cell1Weight1Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (947715733/5000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (130723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130723/150000:ℚ))
  have h0 : (((947715733/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight1Corner2 : MinorBoxPowers := ⟨⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(9541129805335,9541706627494),(9541129805335,9541706627494)⟩,⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(9997507030290,9997516029066),(9997507030290,9997516029066)⟩,⟨(51417201599837,51438010821156),(51432774275356,51453593649604)⟩⟩
private theorem minor310Cell1Weight1Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (947715733/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (130723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130723/150000:ℚ))
  have h0 : (((947715733/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight1Corner3 : MinorBoxPowers := ⟨⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(10472987740141,10473611471741),(10472987740141,10473611471741)⟩,⟨(6521243271992,6524832370297),(6521243271992,6524832370297)⟩,⟨(10334203783478,10335434752434),(10334203783478,10335434752434)⟩,⟨(54482705021414,54505534907718),(54498802426389,54521643038235)⟩⟩
private theorem minor310Cell1Weight1Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (947715733/5000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (130723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130723/150000:ℚ))
  have h0 : (((947715733/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight1 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(123323/150000:ℚ), (130723/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (947715733/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(123323/150000:ℚ), (130723/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight1Corner0Sound p hp) (minor310Cell1Weight1Corner1Sound p hp) (minor310Cell1Weight1Corner2Sound p hp) (minor310Cell1Weight1Corner3Sound p hp)


private theorem minor310Cell1Weight2First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (28927/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (28927/150000 : ℝ)
  have h2 : (⟨(28927/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28927/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(231268077/200000000000:ℚ), (60436383981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17027/150000:ℚ) (11563403850,11664483314)) (right:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10254941305527/1250000000000:ℚ), (82262334658999/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) (right:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41025546924033/5000000000000:ℚ), (4116138552149/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11323050951033/1250000000000:ℚ), (45606815157811/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60039811537/10000000000000:ℚ), (60436383981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) (right:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(246403386547/10000000000000:ℚ), (124136332697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9033613494287/1000000000000:ℚ), (3638689077163/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9033613494287/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight2Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((28927/150000 : ℝ)^p+(197/100 : ℝ)^p) (28927/150000 : ℝ) := by
  let v0 : ℝ := (28927/150000 : ℝ)
  have h0 : (⟨(28927/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28927/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(60039811537/10000000000000:ℚ), (60436383981/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) (right:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(10254941305527/1250000000000:ℚ), (82262334658999/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) (right:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82099570255753/10000000000000:ℚ), (4116138552149/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(90637925562351/10000000000000:ℚ), (45606815157811/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(246403386547/10000000000000:ℚ), (124136332697/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(90389652896957/10000000000000:ℚ), (3638689077163/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (90389652896957/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight2Data : MinorBoxPowers := ⟨⟨(60039811537,60436383981),(60039811537,60436383981)⟩,⟨(60039811537,60436383981),(60039811537,60436383981)⟩,⟨(82039530444216,82262334658999),(82039530444216,82262334658999)⟩,⟨(260633415040,264087835754),(260633415040,264087835754)⟩,⟨(342488404548833,342787608536321),(344053726634764,344354686159632)⟩⟩

private theorem minor310Cell1Weight2 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(1542171/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight2First p hp y hy)
  have boundY : minorWeight p (28927/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (28927/150000 : ℝ) (28927/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (28927/150000 : ℝ) y,minorWeight_swap p (28927/150000 : ℝ) (28927/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(28927/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (28927/150000:ℚ)) (RatInterval.point_contains (28927/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell1Weight2Data.range (RatInterval.point (28927/150000:ℚ)) (RatInterval.point (28927/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((1542171/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight3First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17027/150000 : ℝ)^p) (28927/150000 : ℝ) := by
  let v0 : ℝ := (17027/150000 : ℝ)
  have h0 : (⟨(17027/150000:ℚ), (17027/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17027/150000:ℚ)
  let v2 : ℝ := (28927/150000 : ℝ)
  have h2 : (⟨(28927/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28927/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(10254941305527/1250000000000:ℚ), (45151032925613/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) (right:=powerIntervalFromScaled (203/100:ℚ) (90046679288346,90302065851226)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(231268077/200000000000:ℚ), (5832241657/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17027/150000:ℚ) (11563403850,11664483314)) (right:=powerIntervalFromScaled (17027/150000:ℚ) (11563403850,11664483314)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(41025546924033/5000000000000:ℚ), (4515686516727/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11323050951033/1250000000000:ℚ), (100067613210671/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(60039811537/10000000000000:ℚ), (60436383981/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) (right:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(246403386547/10000000000000:ℚ), (124136332697/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9033613494287/1000000000000:ℚ), (24955302456031/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9033613494287/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight3Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((28927/150000 : ℝ)^p+(17027/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (28927/150000 : ℝ)
  have h0 : (⟨(28927/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28927/150000:ℚ)
  let v2 : ℝ := (17027/150000 : ℝ)
  have h2 : (⟨(17027/150000:ℚ), (17027/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17027/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60039811537/10000000000000:ℚ), (60436383981/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) (right:=powerIntervalFromScaled (28927/150000:ℚ) (60039811537,60436383981)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(231268077/200000000000:ℚ), (5832241657/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17027/150000:ℚ) (11563403850,11664483314)) (right:=powerIntervalFromScaled (17027/150000:ℚ) (11563403850,11664483314)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(71603215387/10000000000000:ℚ), (14420173459/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(79049949787/10000000000000:ℚ), (79887760963/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(10254941305527/1250000000000:ℚ), (82262334658999/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) (right:=powerIntervalFromScaled (197/100:ℚ) (82039530444216,82262334658999)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(168345116471531/5000000000000:ℚ), (10560427211849/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-337854620829381/10000000000000:ℚ), (-336610345182099/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-336610345182099/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight3Data : MinorBoxPowers := ⟨⟨(60039811537,60436383981),(60039811537,60436383981)⟩,⟨(82039530444216,82262334658999),(82039530444216,82262334658999)⟩,⟨(11563403850,11664483314),(11563403850,11664483314)⟩,⟨(3422028528933,3435301922374),(3422028528933,3435301922374)⟩,⟨(342149419663043,342448243705647),(343712046790166,344012622964235)⟩⟩

private theorem minor310Cell1Weight3 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17027/150000 : ℝ)^p) : minorWeight p x y z≤(100403559/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17027/150000:ℚ), (28927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17027/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight3First p hp y hy)
  have boundY : minorWeight p (28927/150000 : ℝ) y (17027/150000 : ℝ)≤minorWeight p (28927/150000 : ℝ) (197/100 : ℝ) (17027/150000 : ℝ) := by
    rw [minorWeight_swap p (28927/150000 : ℝ) y,minorWeight_swap p (28927/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(28927/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (28927/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (17027/150000:ℚ))
  have exactUpper : ((minor310Cell1Weight3Data.range (RatInterval.point (28927/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (17027/150000:ℚ))).hi:ℝ)≤
      (((100403559/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight4Corner0 : MinorBoxPowers := ⟨⟨(13386275298883,13391307221663),(13386275298883,13391307221663)⟩,⟨(13386275298883,13391307221663),(13386275298883,13391307221663)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(12305469104171,12314722134884),(12305469104171,12314722134884)⟩,⟨(123541601311515,123618376374801),(123651153243748,123728023489518)⟩⟩
private theorem minor310Cell1Weight4Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (112070139/1250000000 : ℝ)≤minorWeight p (164777/150000 : ℝ) (164777/150000 : ℝ) (181177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (164777/150000:ℚ))
    (RatInterval.point_contains (164777/150000:ℚ)) (RatInterval.point_contains (181177/150000:ℚ))
  have h0 : (((112070139/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight4Corner0.range
    (RatInterval.point (164777/150000:ℚ)) (RatInterval.point (164777/150000:ℚ))
    (RatInterval.point (181177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight4Corner1 : MinorBoxPowers := ⟨⟨(13386275298883,13391307221663),(13386275298883,13391307221663)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(13664385945852,13679851676041),(13664385945852,13679851676041)⟩,⟨(145509502175687,145605818053249),(145668861365955,145765322155299)⟩⟩
private theorem minor310Cell1Weight4Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (112070139/1250000000 : ℝ)≤minorWeight p (164777/150000 : ℝ) (181177/150000 : ℝ) (181177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (164777/150000:ℚ))
    (RatInterval.point_contains (181177/150000:ℚ)) (RatInterval.point_contains (181177/150000:ℚ))
  have h0 : (((112070139/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight4Corner1.range
    (RatInterval.point (164777/150000:ℚ)) (RatInterval.point (181177/150000:ℚ))
    (RatInterval.point (181177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight4Corner2 : MinorBoxPowers := ⟨⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(13386275298883,13391307221663),(13386275298883,13391307221663)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(13664385945852,13679851676041),(13664385945852,13679851676041)⟩,⟨(145509502175687,145605818053249),(145668861365955,145765322155299)⟩⟩
private theorem minor310Cell1Weight4Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (112070139/1250000000 : ℝ)≤minorWeight p (181177/150000 : ℝ) (164777/150000 : ℝ) (181177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (181177/150000:ℚ))
    (RatInterval.point_contains (164777/150000:ℚ)) (RatInterval.point_contains (181177/150000:ℚ))
  have h0 : (((112070139/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight4Corner2.range
    (RatInterval.point (181177/150000:ℚ)) (RatInterval.point (164777/150000:ℚ))
    (RatInterval.point (181177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight4Corner3 : MinorBoxPowers := ⟨⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(17970685469619,17984264874209),(17970685469619,17984264874209)⟩,⟨(15173370612415,15196310548361),(15173370612415,15196310548361)⟩,⟨(168907232430553,169025263837802),(169121435058003,169239669153161)⟩⟩
private theorem minor310Cell1Weight4Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (112070139/1250000000 : ℝ)≤minorWeight p (181177/150000 : ℝ) (181177/150000 : ℝ) (181177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (181177/150000:ℚ))
    (RatInterval.point_contains (181177/150000:ℚ)) (RatInterval.point_contains (181177/150000:ℚ))
  have h0 : (((112070139/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight4Corner3.range
    (RatInterval.point (181177/150000:ℚ)) (RatInterval.point (181177/150000:ℚ))
    (RatInterval.point (181177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight4 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(164777/150000:ℚ), (181177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(164777/150000:ℚ), (181177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(164777/150000:ℚ), (181177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (112070139/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(164777/150000:ℚ), (181177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight4Corner0Sound p hp) (minor310Cell1Weight4Corner1Sound p hp) (minor310Cell1Weight4Corner2Sound p hp) (minor310Cell1Weight4Corner3Sound p hp)


private def minor310Cell1Weight5Corner0 : MinorBoxPowers := ⟨⟨(5105395251047,5109814526825),(5105395251047,5109814526825)⟩,⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(7607741366770,7615254457663),(7607741366770,7615254457663)⟩,⟨(47034345560207,47052345014876),(47055747889199,47073760826444)⟩⟩
private theorem minor310Cell1Weight5Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (306252421/2000000000 : ℝ)≤minorWeight p (120823/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120823/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((306252421/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight5Corner0.range
    (RatInterval.point (120823/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight5Corner1 : MinorBoxPowers := ⟨⟨(5105395251047,5109814526825),(5105395251047,5109814526825)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(8130856629880,8136932643269),(8130856629880,8136932643269)⟩,⟨(53026326210045,53048190635666),(53049408553011,53071288203914)⟩⟩
private theorem minor310Cell1Weight5Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (306252421/2000000000 : ℝ)≤minorWeight p (120823/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120823/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((306252421/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight5Corner1.range
    (RatInterval.point (120823/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight5Corner2 : MinorBoxPowers := ⟨⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(8477498669130,8482555142334),(8477498669130,8482555142334)⟩,⟨(52852543449123,52874293326215),(52871240053625,52893002247769)⟩⟩
private theorem minor310Cell1Weight5Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (306252421/2000000000 : ℝ)≤minorWeight p (133223/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (133223/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((306252421/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight5Corner2.range
    (RatInterval.point (133223/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight5Corner3 : MinorBoxPowers := ⟨⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(9060419240824,9063647212278),(9060419240824,9063647212278)⟩,⟨(59123425402574,59149394728535),(59143633864846,59169617064119)⟩⟩
private theorem minor310Cell1Weight5Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (306252421/2000000000 : ℝ)≤minorWeight p (133223/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (133223/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((306252421/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight5Corner3.range
    (RatInterval.point (133223/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight5 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120823/150000:ℚ), (133223/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (306252421/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight5Corner0Sound p hp) (minor310Cell1Weight5Corner1Sound p hp) (minor310Cell1Weight5Corner2Sound p hp) (minor310Cell1Weight5Corner3Sound p hp)


private def minor310Cell1Weight6Corner0 : MinorBoxPowers := ⟨⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(9347299604261,9349577572498),(9347299604261,9349577572498)⟩,⟨(46868788846840,46886684089122),(46886011890211,46903917967089)⟩⟩
private theorem minor310Cell1Weight6Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (225504829/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (133223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (133223/150000:ℚ))
  have h0 : (((225504829/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (133223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight6Corner1 : MinorBoxPowers := ⟨⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(9990028484767,9990064465131),(9990028484767,9990064465131)⟩,⟨(52852543449123,52874293326215),(52871240053625,52893002247769)⟩⟩
private theorem minor310Cell1Weight6Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (225504829/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (133223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (133223/150000:ℚ))
  have h0 : (((225504829/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (133223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight6Corner2 : MinorBoxPowers := ⟨⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(9096756088061,9097864475508),(9096756088061,9097864475508)⟩,⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(9990028484767,9990064465131),(9990028484767,9990064465131)⟩,⟨(52852543449123,52874293326215),(52871240053625,52893002247769)⟩⟩
private theorem minor310Cell1Weight6Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (225504829/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (133223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (133223/150000:ℚ))
  have h0 : (((225504829/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (133223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight6Corner3 : MinorBoxPowers := ⟨⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(10960913374661,10962209417165),(10960913374661,10962209417165)⟩,⟨(6916725634729,6920008008928),(6916725634729,6920008008928)⟩,⟨(10674427506867,10676951991674),(10674427506867,10676951991674)⟩,⟨(59123425402574,59149394728535),(59143633864846,59169617064119)⟩⟩
private theorem minor310Cell1Weight6Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (225504829/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (133223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (133223/150000:ℚ))
  have h0 : (((225504829/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (133223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight6 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120823/150000:ℚ), (133223/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (225504829/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120823/150000:ℚ), (133223/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight6Corner0Sound p hp) (minor310Cell1Weight6Corner1Sound p hp) (minor310Cell1Weight6Corner2Sound p hp) (minor310Cell1Weight6Corner3Sound p hp)


private theorem minor310Cell1Weight7First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (33677/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (33677/150000 : ℝ)
  have h2 : (⟨(33677/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33677/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2092074289/5000000000000:ℚ), (24221197147/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12277/150000:ℚ) (4184148578,4226249128)) (right:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39111689279207/5000000000000:ℚ), (3921550219393/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) (right:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4889222669187/625000000000:ℚ), (613499134191/78125000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86363229228519/10000000000000:ℚ), (17401780241501/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(96307600921/10000000000000:ℚ), (24221197147/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) (right:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(395246394179/10000000000000:ℚ), (2487516947/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85965226516999/10000000000000:ℚ), (43306827406663/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85965226516999/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight7Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((33677/150000 : ℝ)^p+(97/50 : ℝ)^p) (33677/150000 : ℝ) := by
  let v0 : ℝ := (33677/150000 : ℝ)
  have h0 : (⟨(33677/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33677/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(96307600921/10000000000000:ℚ), (24221197147/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) (right:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39111689279207/5000000000000:ℚ), (3921550219393/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) (right:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15663937231867/2000000000000:ℚ), (613499134191/78125000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17292986703981/2000000000000:ℚ), (17401780241501/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(395246394179/10000000000000:ℚ), (2487516947/62500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17213386161677/2000000000000:ℚ), (43306827406663/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17213386161677/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight7Data : MinorBoxPowers := ⟨⟨(96307600921,96884788588),(96307600921,96884788588)⟩,⟨(96307600921,96884788588),(96307600921,96884788588)⟩,⟨(78223378558414,78431004387860),(78223378558414,78431004387860)⟩,⟨(365050188892,369438915253),(365050188892,369438915253)⟩,⟨(316711237386728,316981792604769),(318127321351550,318399437303815)⟩⟩

private theorem minor310Cell1Weight7 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(11664851/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight7First p hp y hy)
  have boundY : minorWeight p (33677/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (33677/150000 : ℝ) (33677/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (33677/150000 : ℝ) y,minorWeight_swap p (33677/150000 : ℝ) (33677/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(33677/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (33677/150000:ℚ)) (RatInterval.point_contains (33677/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell1Weight7Data.range (RatInterval.point (33677/150000:ℚ)) (RatInterval.point (33677/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((11664851/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight8First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(12277/150000 : ℝ)^p) (33677/150000 : ℝ) := by
  let v0 : ℝ := (12277/150000 : ℝ)
  have h0 : (⟨(12277/150000:ℚ), (12277/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12277/150000:ℚ)
  let v2 : ℝ := (33677/150000 : ℝ)
  have h2 : (⟨(33677/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33677/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39111689279207/5000000000000:ℚ), (47257345727149/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) (right:=powerIntervalFromScaled (103/50:ℚ) (94241860665276,94514691454298)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2092074289/5000000000000:ℚ), (528281141/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12277/150000:ℚ) (4184148578,4226249128)) (right:=powerIntervalFromScaled (12277/150000:ℚ) (4184148578,4226249128)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4889222669187/625000000000:ℚ), (47259458851713/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86363229228519/10000000000000:ℚ), (104726960815397/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(96307600921/10000000000000:ℚ), (24221197147/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) (right:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(395246394179/10000000000000:ℚ), (2487516947/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(85965226516999/10000000000000:ℚ), (52165857210609/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (85965226516999/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight8Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((33677/150000 : ℝ)^p+(12277/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (33677/150000 : ℝ)
  have h0 : (⟨(33677/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33677/150000:ℚ)
  let v2 : ℝ := (12277/150000 : ℝ)
  have h2 : (⟨(12277/150000:ℚ), (12277/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12277/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(96307600921/10000000000000:ℚ), (24221197147/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) (right:=powerIntervalFromScaled (33677/150000:ℚ) (96307600921,96884788588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2092074289/5000000000000:ℚ), (528281141/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12277/150000:ℚ) (4184148578,4226249128)) (right:=powerIntervalFromScaled (12277/150000:ℚ) (4184148578,4226249128)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(100491749499/10000000000000:ℚ), (25277759429/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(55471445723/5000000000000:ℚ), (11203102979/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39111689279207/5000000000000:ℚ), (3921550219393/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) (right:=powerIntervalFromScaled (97/50:ℚ) (78223378558414,78431004387860)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(321028745603731/10000000000000:ℚ), (322194566025329/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-322083623133883/10000000000000:ℚ), (-320916714573941/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-320916714573941/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight8Data : MinorBoxPowers := ⟨⟨(96307600921,96884788588),(96307600921,96884788588)⟩,⟨(78223378558414,78431004387860),(78223378558414,78431004387860)⟩,⟨(4184148578,4226249128),(4184148578,4226249128)⟩,⟨(3981627300269,3994886362906),(3981627300269,3994886362906)⟩,⟨(316087207608257,316357075549887),(317498535510928,317769958255187)⟩⟩

private theorem minor310Cell1Weight8 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(12277/150000 : ℝ)^p) : minorWeight p x y z≤(15798197/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12277/150000:ℚ), (33677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(12277/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight8First p hp y hy)
  have boundY : minorWeight p (33677/150000 : ℝ) y (12277/150000 : ℝ)≤minorWeight p (33677/150000 : ℝ) (97/50 : ℝ) (12277/150000 : ℝ) := by
    rw [minorWeight_swap p (33677/150000 : ℝ) y,minorWeight_swap p (33677/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(33677/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (33677/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (12277/150000:ℚ))
  have exactUpper : ((minor310Cell1Weight8Data.range (RatInterval.point (33677/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (12277/150000:ℚ))).hi:ℝ)≤
      (((15798197/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight9Corner0 : MinorBoxPowers := ⟨⟨(11698774188125,11701139795384),(11698774188125,11701139795384)⟩,⟨(11698774188125,11701139795384),(11698774188125,11701139795384)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(11180751020757,11185273193677),(11180751020757,11185273193677)⟩,⟨(118347067413948,118419357254470),(118452142688072,118524522705239)⟩⟩
private theorem minor310Cell1Weight9Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (799940639/10000000000 : ℝ)≤minorWeight p (157777/150000 : ℝ) (157777/150000 : ℝ) (188177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (157777/150000:ℚ))
    (RatInterval.point_contains (157777/150000:ℚ)) (RatInterval.point_contains (188177/150000:ℚ))
  have h0 : (((799940639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight9Corner0.range
    (RatInterval.point (157777/150000:ℚ)) (RatInterval.point (157777/150000:ℚ))
    (RatInterval.point (188177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight9Corner1 : MinorBoxPowers := ⟨⟨(11698774188125,11701139795384),(11698774188125,11701139795384)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(13581639508370,13596712352506),(13581639508370,13596712352506)⟩,⟨(159635458291889,159744781923784),(159836160554406,159945671296553)⟩⟩
private theorem minor310Cell1Weight9Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (799940639/10000000000 : ℝ)≤minorWeight p (157777/150000 : ℝ) (188177/150000 : ℝ) (188177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (157777/150000:ℚ))
    (RatInterval.point_contains (188177/150000:ℚ)) (RatInterval.point_contains (188177/150000:ℚ))
  have h0 : (((799940639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight9Corner1.range
    (RatInterval.point (157777/150000:ℚ)) (RatInterval.point (188177/150000:ℚ))
    (RatInterval.point (188177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight9Corner2 : MinorBoxPowers := ⟨⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(11698774188125,11701139795384),(11698774188125,11701139795384)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(13581639508370,13596712352506),(13581639508370,13596712352506)⟩,⟨(159635458291889,159744781923784),(159836160554406,159945671296553)⟩⟩
private theorem minor310Cell1Weight9Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (799940639/10000000000 : ℝ)≤minorWeight p (188177/150000 : ℝ) (157777/150000 : ℝ) (188177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (188177/150000:ℚ))
    (RatInterval.point_contains (157777/150000:ℚ)) (RatInterval.point_contains (188177/150000:ℚ))
  have h0 : (((799940639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight9Corner2.range
    (RatInterval.point (188177/150000:ℚ)) (RatInterval.point (157777/150000:ℚ))
    (RatInterval.point (188177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight9Corner3 : MinorBoxPowers := ⟨⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(20214698754190,20233041618362),(20214698754190,20233041618362)⟩,⟨(16498080620244,16528034997062),(16498080620244,16528034997062)⟩,⟨(205773777852268,205927618016009),(206087158877756,206241310890403)⟩⟩
private theorem minor310Cell1Weight9Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (799940639/10000000000 : ℝ)≤minorWeight p (188177/150000 : ℝ) (188177/150000 : ℝ) (188177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (188177/150000:ℚ))
    (RatInterval.point_contains (188177/150000:ℚ)) (RatInterval.point_contains (188177/150000:ℚ))
  have h0 : (((799940639/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight9Corner3.range
    (RatInterval.point (188177/150000:ℚ)) (RatInterval.point (188177/150000:ℚ))
    (RatInterval.point (188177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight9 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(157777/150000:ℚ), (188177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(157777/150000:ℚ), (188177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(157777/150000:ℚ), (188177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (799940639/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(157777/150000:ℚ), (188177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight9Corner0Sound p hp) (minor310Cell1Weight9Corner1Sound p hp) (minor310Cell1Weight9Corner2Sound p hp) (minor310Cell1Weight9Corner3Sound p hp)


private def minor310Cell1Weight10Corner0 : MinorBoxPowers := ⟨⟨(4784178274947,4788719985340),(4784178274947,4788719985340)⟩,⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(7306262367866,7314545377970),(7306262367866,7314545377970)⟩,⟨(46258453737207,46275966047240),(46283865979089,46301394193548)⟩⟩
private theorem minor310Cell1Weight10Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1458457523/10000000000 : ℝ)≤minorWeight p (39441/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39441/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1458457523/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight10Corner0.range
    (RatInterval.point (39441/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight10Corner1 : MinorBoxPowers := ⟨⟨(4784178274947,4788719985340),(4784178274947,4788719985340)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(8072952139396,8079193335712),(8072952139396,8079193335712)⟩,⟨(55300550015891,55323926304744),(55329276804743,55352672340608)⟩⟩
private theorem minor310Cell1Weight10Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1458457523/10000000000 : ℝ)≤minorWeight p (39441/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39441/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1458457523/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight10Corner1.range
    (RatInterval.point (39441/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight10Corner2 : MinorBoxPowers := ⟨⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(8505789761505,8510760744618),(8505789761505,8510760744618)⟩,⟨(54454760014218,54477571283834),(54476547396549,54499373180400)⟩⟩
private theorem minor310Cell1Weight10Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1458457523/10000000000 : ℝ)≤minorWeight p (45241/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (45241/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1458457523/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight10Corner2.range
    (RatInterval.point (45241/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight10Corner3 : MinorBoxPowers := ⟨⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(9398353110668,9400458666487),(9398353110668,9400458666487)⟩,⟨(64080723177685,64110145543564),(64105492119700,64134931983020)⟩⟩
private theorem minor310Cell1Weight10Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1458457523/10000000000 : ℝ)≤minorWeight p (45241/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (45241/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1458457523/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight10Corner3.range
    (RatInterval.point (45241/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight10 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39441/50000:ℚ), (45241/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1458457523/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight10Corner0Sound p hp) (minor310Cell1Weight10Corner1Sound p hp) (minor310Cell1Weight10Corner2Sound p hp) (minor310Cell1Weight10Corner3Sound p hp)


private def minor310Cell1Weight11Corner0 : MinorBoxPowers := ⟨⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(9029994201350,9033321026017),(9029994201350,9033321026017)⟩,⟨(45471796382834,45488818074811),(45490746909650,45507780381261)⟩⟩
private theorem minor310Cell1Weight11Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (343671981/2000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (45241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45241/50000:ℚ))
  have h0 : (((343671981/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight11Corner1 : MinorBoxPowers := ⟨⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(9977565454963,9977646355513),(9977565454963,9977646355513)⟩,⟨(54454760014218,54477571283834),(54476547396549,54499373180400)⟩⟩
private theorem minor310Cell1Weight11Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (343671981/2000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (45241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45241/50000:ℚ))
  have h0 : (((343671981/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight11Corner2 : MinorBoxPowers := ⟨⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(8666634450804,8668230781740),(8666634450804,8668230781740)⟩,⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(9977565454963,9977646355513),(9977565454963,9977646355513)⟩,⟨(54454760014218,54477571283834),(54476547396549,54499373180400)⟩⟩
private theorem minor310Cell1Weight11Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (343671981/2000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (45241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45241/50000:ℚ))
  have h0 : (((343671981/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight11Corner3 : MinorBoxPowers := ⟨⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(11464020804906,11466039424571),(11464020804906,11466039424571)⟩,⟨(7328165880947,7331098298131),(7328165880947,7331098298131)⟩,⟨(11020689567982,11024571022783),(11020689567982,11024571022783)⟩,⟨(64080723177685,64110145543564),(64105492119700,64134931983020)⟩⟩
private theorem minor310Cell1Weight11Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (343671981/2000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (45241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45241/50000:ℚ))
  have h0 : (((343671981/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight11 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39441/50000:ℚ), (45241/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (343671981/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39441/50000:ℚ), (45241/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight11Corner0Sound p hp) (minor310Cell1Weight11Corner1Sound p hp) (minor310Cell1Weight11Corner2Sound p hp) (minor310Cell1Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell1Weight12First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (12809/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (12809/50000 : ℝ)
  have h2 : (⟨(12809/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12809/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(182927617/2000000000000:ℚ), (145923207421/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/50000:ℚ) (914638085,925650756)) (right:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(74529390902347/10000000000000:ℚ), (37361276814441/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) (right:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4658144096277/625000000000:ℚ), (74868476836303/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20570364329159/2500000000000:ℚ), (2592321010457/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(145130451999/10000000000000:ℚ), (145923207421/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) (right:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(595615375003/10000000000000:ℚ), (299726268043/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1633640095611/200000000000:ℚ), (82358656959621/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1633640095611/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight12Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((12809/50000 : ℝ)^p+(191/100 : ℝ)^p) (12809/50000 : ℝ) := by
  let v0 : ℝ := (12809/50000 : ℝ)
  have h0 : (⟨(12809/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12809/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(145130451999/10000000000000:ℚ), (145923207421/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) (right:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(74529390902347/10000000000000:ℚ), (37361276814441/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) (right:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37337260677173/5000000000000:ℚ), (74868476836303/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(82440671575197/10000000000000:ℚ), (2592321010457/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(595615375003/10000000000000:ℚ), (299726268043/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(81841219039111/10000000000000:ℚ), (82358656959621/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (81841219039111/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight12Data : MinorBoxPowers := ⟨⟨(145130451999,145923207421),(145130451999,145923207421)⟩,⟨(145130451999,145923207421),(145130451999,145923207421)⟩,⟨(74529390902347,74722553628882),(74529390902347,74722553628882)⟩,⟨(489030797563,494387917857),(489030797563,494387917857)⟩,⟨(292721180640700,292965539190229),(294000691892722,294246435703636)⟩⟩

private theorem minor310Cell1Weight12 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(844469/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight12First p hp y hy)
  have boundY : minorWeight p (12809/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (12809/50000 : ℝ) (12809/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (12809/50000 : ℝ) y,minorWeight_swap p (12809/50000 : ℝ) (12809/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(12809/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (12809/50000:ℚ)) (RatInterval.point_contains (12809/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell1Weight12Data.range (RatInterval.point (12809/50000:ℚ)) (RatInterval.point (12809/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((844469/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight13First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2509/50000 : ℝ)^p) (12809/50000 : ℝ) := by
  let v0 : ℝ := (2509/50000 : ℝ)
  have h0 : (⟨(2509/50000:ℚ), (2509/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2509/50000:ℚ)
  let v2 : ℝ := (12809/50000 : ℝ)
  have h2 : (⟨(12809/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12809/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(74529390902347/10000000000000:ℚ), (98858645841889/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) (right:=powerIntervalFromScaled (209/100:ℚ) (98567575021377,98858645841889)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(182927617/2000000000000:ℚ), (231412689/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/50000:ℚ) (914638085,925650756)) (right:=powerIntervalFromScaled (2509/50000:ℚ) (914638085,925650756)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4658144096277/625000000000:ℚ), (19771914298529/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20570364329159/2500000000000:ℚ), (109536405213851/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(145130451999/10000000000000:ℚ), (145923207421/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) (right:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(595615375003/10000000000000:ℚ), (299726268043/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1633640095611/200000000000:ℚ), (106387490077/9765625000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1633640095611/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight13Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((12809/50000 : ℝ)^p+(2509/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (12809/50000 : ℝ)
  have h0 : (⟨(12809/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12809/50000:ℚ)
  let v2 : ℝ := (2509/50000 : ℝ)
  have h2 : (⟨(2509/50000:ℚ), (2509/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2509/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(145130451999/10000000000000:ℚ), (145923207421/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) (right:=powerIntervalFromScaled (12809/50000:ℚ) (145130451999,145923207421)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(182927617/2000000000000:ℚ), (231412689/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2509/50000:ℚ) (914638085,925650756)) (right:=powerIntervalFromScaled (2509/50000:ℚ) (914638085,925650756)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(36511272521/2500000000000:ℚ), (146848858177/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(40308444863/2500000000000:ℚ), (162708534861/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(74529390902347/10000000000000:ℚ), (37361276814441/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) (right:=powerIntervalFromScaled (191/100:ℚ) (74529390902347,74722553628882)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(4779197191613/156250000000:ℚ), (38370031288431/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-76699754131999/2500000000000:ℚ), (-305705911728371/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-305705911728371/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight13Data : MinorBoxPowers := ⟨⟨(145130451999,145923207421),(145130451999,145923207421)⟩,⟨(74529390902347,74722553628882),(74529390902347,74722553628882)⟩,⟨(914638085,925650756),(914638085,925650756)⟩,⟨(4529529329412,4542498177892),(4529529329412,4542498177892)⟩,⟨(291775124842878,292018460035566),(293047832105792,293292544172870)⟩⟩

private theorem minor310Cell1Weight13 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2509/50000 : ℝ)^p) : minorWeight p x y z≤(155684903/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2509/50000:ℚ), (12809/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2509/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight13First p hp y hy)
  have boundY : minorWeight p (12809/50000 : ℝ) y (2509/50000 : ℝ)≤minorWeight p (12809/50000 : ℝ) (191/100 : ℝ) (2509/50000 : ℝ) := by
    rw [minorWeight_swap p (12809/50000 : ℝ) y,minorWeight_swap p (12809/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(12809/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (12809/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (2509/50000:ℚ))
  have exactUpper : ((minor310Cell1Weight13Data.range (RatInterval.point (12809/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (2509/50000:ℚ))).hi:ℝ)≤
      (((155684903/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight14Corner0 : MinorBoxPowers := ⟨⟨(10161665057783,10161875066208),(10161665057783,10161875066208)⟩,⟨(10161665057783,10161875066208),(10161665057783,10161875066208)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(10114732373859,10115150455136),(10114732373859,10115150455136)⟩,⟨(115413764520071,115483546359034),(115523198861907,115593073940012)⟩⟩
private theorem minor310Cell1Weight14Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (358355913/5000000000 : ℝ)≤minorWeight p (50259/50000 : ℝ) (50259/50000 : ℝ) (65059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (50259/50000:ℚ))
    (RatInterval.point_contains (50259/50000:ℚ)) (RatInterval.point_contains (65059/50000:ℚ))
  have h0 : (((358355913/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight14Corner0.range
    (RatInterval.point (50259/50000:ℚ)) (RatInterval.point (50259/50000:ℚ))
    (RatInterval.point (65059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight14Corner1 : MinorBoxPowers := ⟨⟨(10161665057783,10161875066208),(10161665057783,10161875066208)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(13449485307554,13463934484755),(13449485307554,13463934484755)⟩,⟨(177039953148580,177165726488216),(177296769581461,177422788925153)⟩⟩
private theorem minor310Cell1Weight14Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (358355913/5000000000 : ℝ)≤minorWeight p (50259/50000 : ℝ) (65059/50000 : ℝ) (65059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (50259/50000:ℚ))
    (RatInterval.point_contains (65059/50000:ℚ)) (RatInterval.point_contains (65059/50000:ℚ))
  have h0 : (((358355913/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight14Corner1.range
    (RatInterval.point (50259/50000:ℚ)) (RatInterval.point (65059/50000:ℚ))
    (RatInterval.point (65059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight14Corner2 : MinorBoxPowers := ⟨⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(10161665057783,10161875066208),(10161665057783,10161875066208)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(13449485307554,13463934484755),(13449485307554,13463934484755)⟩,⟨(177039953148580,177165726488216),(177296769581461,177422788925153)⟩⟩
private theorem minor310Cell1Weight14Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (358355913/5000000000 : ℝ)≤minorWeight p (65059/50000 : ℝ) (50259/50000 : ℝ) (65059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65059/50000:ℚ))
    (RatInterval.point_contains (50259/50000:ℚ)) (RatInterval.point_contains (65059/50000:ℚ))
  have h0 : (((358355913/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight14Corner2.range
    (RatInterval.point (65059/50000:ℚ)) (RatInterval.point (50259/50000:ℚ))
    (RatInterval.point (65059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight14Corner3 : MinorBoxPowers := ⟨⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(22641397283426,22665253184966),(22641397283426,22665253184966)⟩,⟨(17883681777446,17921387587243),(17883681777446,17921387587243)⟩,⟨(248885637973511,249083417530200),(249325783961774,249524022236603)⟩⟩
private theorem minor310Cell1Weight14Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (358355913/5000000000 : ℝ)≤minorWeight p (65059/50000 : ℝ) (65059/50000 : ℝ) (65059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65059/50000:ℚ))
    (RatInterval.point_contains (65059/50000:ℚ)) (RatInterval.point_contains (65059/50000:ℚ))
  have h0 : (((358355913/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight14Corner3.range
    (RatInterval.point (65059/50000:ℚ)) (RatInterval.point (65059/50000:ℚ))
    (RatInterval.point (65059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight14 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(50259/50000:ℚ), (65059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(50259/50000:ℚ), (65059/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(50259/50000:ℚ), (65059/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (358355913/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(50259/50000:ℚ), (65059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight14Corner0Sound p hp) (minor310Cell1Weight14Corner1Sound p hp) (minor310Cell1Weight14Corner2Sound p hp) (minor310Cell1Weight14Corner3Sound p hp)


private def minor310Cell1Weight15Corner0 : MinorBoxPowers := ⟨⟨(4476954032813,4481586890426),(4476954032813,4481586890426)⟩,⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(7011342713048,7020335545213),(7011342713048,7020335545213)⟩,⟨(45622231641055,45639346897189),(45651566275507,45668699790806)⟩⟩
private theorem minor310Cell1Weight15Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1385136433/10000000000 : ℝ)≤minorWeight p (115823/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (115823/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1385136433/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight15Corner0.range
    (RatInterval.point (115823/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight15Corner1 : MinorBoxPowers := ⟨⟨(4476954032813,4481586890426),(4476954032813,4481586890426)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(8009666483863,8016086503447),(8009666483863,8016086503447)⟩,⟨(57765937542926,57790978880798),(57800765613558,57825830662322)⟩⟩
private theorem minor310Cell1Weight15Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1385136433/10000000000 : ℝ)≤minorWeight p (115823/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (115823/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1385136433/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight15Corner1.range
    (RatInterval.point (115823/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight15Corner2 : MinorBoxPowers := ⟨⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(8528635139868,8533536841543),(8528635139868,8533536841543)⟩,⟨(56230293636311,56254294717732),(56255147250045,56279165085674)⟩⟩
private theorem minor310Cell1Weight15Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1385136433/10000000000 : ℝ)≤minorWeight p (138223/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (138223/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1385136433/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight15Corner2.range
    (RatInterval.point (138223/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight15Corner3 : MinorBoxPowers := ⟨⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(9743001565987,9743917375688),(9743001565987,9743917375688)⟩,⟨(69370920993231,69404132816783),(69400730731754,69433964198626)⟩⟩
private theorem minor310Cell1Weight15Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1385136433/10000000000 : ℝ)≤minorWeight p (138223/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (138223/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1385136433/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight15Corner3.range
    (RatInterval.point (138223/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight15 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(115823/150000:ℚ), (138223/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1385136433/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight15Corner0Sound p hp) (minor310Cell1Weight15Corner1Sound p hp) (minor310Cell1Weight15Corner2Sound p hp) (minor310Cell1Weight15Corner3Sound p hp)


private def minor310Cell1Weight16Corner0 : MinorBoxPowers := ⟨⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(8718691753129,8723008602048),(8718691753129,8723008602048)⟩,⟨(44227388040162,44243640522379),(44247646740977,44263911677089)⟩⟩
private theorem minor310Cell1Weight16Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1637960367/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (138223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (138223/150000:ℚ))
  have h0 : (((1637960367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (138223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight16Corner1 : MinorBoxPowers := ⟨⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(9960119762540,9960263448092),(9960119762540,9960263448092)⟩,⟨(56230293636311,56254294717732),(56255147250045,56279165085674)⟩⟩
private theorem minor310Cell1Weight16Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1637960367/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (138223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (138223/150000:ℚ))
  have h0 : (((1637960367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (138223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight16Corner2 : MinorBoxPowers := ⟨⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(8250520904049,8252563174021),(8250520904049,8252563174021)⟩,⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(9960119762540,9960263448092),(9960119762540,9960263448092)⟩,⟨(56230293636311,56254294717732),(56255147250045,56279165085674)⟩⟩
private theorem minor310Cell1Weight16Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1637960367/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (138223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (138223/150000:ℚ))
  have h0 : (((1637960367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (138223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight16Corner3 : MinorBoxPowers := ⟨⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(11982554301926,11985347468849),(11982554301926,11985347468849)⟩,⟨(7755896142517,7758433261947),(7755896142517,7758433261947)⟩,⟨(11373008153640,11378310931633),(11373008153640,11378310931633)⟩,⟨(69370920993231,69404132816783),(69400730731754,69433964198626)⟩⟩
private theorem minor310Cell1Weight16Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1637960367/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (138223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (138223/150000:ℚ))
  have h0 : (((1637960367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (138223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight16 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(115823/150000:ℚ), (138223/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1637960367/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(115823/150000:ℚ), (138223/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight16Corner0Sound p hp) (minor310Cell1Weight16Corner1Sound p hp) (minor310Cell1Weight16Corner2Sound p hp) (minor310Cell1Weight16Corner3Sound p hp)


private theorem minor310Cell1Weight17First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (43177/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (43177/150000 : ℝ)
  have h2 : (⟨(43177/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43177/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(20621117/5000000000000:ℚ), (209525255559/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2777/150000:ℚ) (41242234,41905621)) (right:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35477741780861/5000000000000:ℚ), (71134878737367/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) (right:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17738881200989/2500000000000:ℚ), (35672201996463/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(78334899383567/10000000000000:ℚ), (79049599624163/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(208484140643/10000000000000:ℚ), (209525255559/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) (right:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(427809456599/5000000000000:ℚ), (860729749837/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7747416963373/1000000000000:ℚ), (15638796142193/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7747416963373/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight17Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((43177/150000 : ℝ)^p+(47/25 : ℝ)^p) (43177/150000 : ℝ) := by
  let v0 : ℝ := (43177/150000 : ℝ)
  have h0 : (⟨(43177/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43177/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(208484140643/10000000000000:ℚ), (209525255559/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) (right:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35477741780861/5000000000000:ℚ), (71134878737367/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) (right:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14232793540473/2000000000000:ℚ), (35672201996463/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7856502034341/1000000000000:ℚ), (79049599624163/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(427809456599/5000000000000:ℚ), (860729749837/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(77704290593573/10000000000000:ℚ), (15638796142193/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (77704290593573/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight17Data : MinorBoxPowers := ⟨⟨(208484140643,209525255559),(208484140643,209525255559)⟩,⟨(208484140643,209525255559),(208484140643,209525255559)⟩,⟨(70955483561722,71134878737367),(70955483561722,71134878737367)⟩,⟨(633142153950,639481433348),(633142153950,639481433348)⟩,⟨(270447882537568,270668354113804),(271602661299627,271824360472685)⟩⟩

private theorem minor310Cell1Weight17 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(945811/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight17First p hp y hy)
  have boundY : minorWeight p (43177/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (43177/150000 : ℝ) (43177/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (43177/150000 : ℝ) y,minorWeight_swap p (43177/150000 : ℝ) (43177/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(43177/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (43177/150000:ℚ)) (RatInterval.point_contains (43177/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell1Weight17Data.range (RatInterval.point (43177/150000:ℚ)) (RatInterval.point (43177/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((945811/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight18First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2777/150000 : ℝ)^p) (43177/150000 : ℝ) := by
  let v0 : ℝ := (2777/150000 : ℝ)
  have h0 : (⟨(2777/150000:ℚ), (2777/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2777/150000:ℚ)
  let v2 : ℝ := (43177/150000 : ℝ)
  have h2 : (⟨(43177/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43177/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35477741780861/5000000000000:ℚ), (5166802488817/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) (right:=powerIntervalFromScaled (53/25:ℚ) (103025922597543,103336049776340)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(20621117/5000000000000:ℚ), (41905621/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2777/150000:ℚ) (41242234,41905621)) (right:=powerIntervalFromScaled (2777/150000:ℚ) (41242234,41905621)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17738881200989/2500000000000:ℚ), (103336091681961/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(78334899383567/10000000000000:ℚ), (114496389583613/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(208484140643/10000000000000:ℚ), (209525255559/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) (right:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(427809456599/5000000000000:ℚ), (860729749837/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7747416963373/1000000000000:ℚ), (22728154134083/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7747416963373/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight18Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((43177/150000 : ℝ)^p+(2777/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (43177/150000 : ℝ)
  have h0 : (⟨(43177/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43177/150000:ℚ)
  let v2 : ℝ := (2777/150000 : ℝ)
  have h2 : (⟨(2777/150000:ℚ), (2777/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2777/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(208484140643/10000000000000:ℚ), (209525255559/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) (right:=powerIntervalFromScaled (43177/150000:ℚ) (208484140643,209525255559)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(20621117/5000000000000:ℚ), (41905621/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2777/150000:ℚ) (41242234,41905621)) (right:=powerIntervalFromScaled (2777/150000:ℚ) (41242234,41905621)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(208525382877/10000000000000:ℚ), (10478358059/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(28776502837/1250000000000:ℚ), (58050103647/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35477741780861/5000000000000:ℚ), (71134878737367/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) (right:=powerIntervalFromScaled (47/25:ℚ) (70955483561722,71134878737367)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(291201304537307/10000000000000:ℚ), (18263880115819/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-36498983728801/1250000000000:ℚ), (-290969104122719/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-290969104122719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight18Data : MinorBoxPowers := ⟨⟨(208484140643,209525255559),(208484140643,209525255559)⟩,⟨(70955483561722,71134878737367),(70955483561722,71134878737367)⟩,⟨(41242234,41905621),(41242234,41905621)⟩,⟨(5064277693433,5076731974142),(5064277693433,5076731974142)⟩,⟨(269123970533526,269343036215657),(270269851922172,270490134349926)⟩⟩

private theorem minor310Cell1Weight18 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2777/150000 : ℝ)^p) : minorWeight p x y z≤(188639161/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2777/150000:ℚ), (43177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2777/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight18First p hp y hy)
  have boundY : minorWeight p (43177/150000 : ℝ) y (2777/150000 : ℝ)≤minorWeight p (43177/150000 : ℝ) (47/25 : ℝ) (2777/150000 : ℝ) := by
    rw [minorWeight_swap p (43177/150000 : ℝ) y,minorWeight_swap p (43177/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(43177/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (43177/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (2777/150000:ℚ))
  have exactUpper : ((minor310Cell1Weight18Data.range (RatInterval.point (43177/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (2777/150000:ℚ))).hi:ℝ)≤
      (((188639161/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight19Corner0 : MinorBoxPowers := ⟨⟨(8766113240321,8767599110435),(8766113240321,8767599110435)⟩,⟨(8766113240321,8767599110435),(8766113240321,8767599110435)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(9103775075556,9106861545775),(9103775075556,9106861545775)⟩,⟨(114629696895966,114698811453677),(114778730142824,114847971433550)⟩⟩
private theorem minor310Cell1Weight19Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (32231671/500000000 : ℝ)≤minorWeight p (143777/150000 : ℝ) (143777/150000 : ℝ) (202177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (143777/150000:ℚ))
    (RatInterval.point_contains (143777/150000:ℚ)) (RatInterval.point_contains (202177/150000:ℚ))
  have h0 : (((32231671/500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight19Corner0.range
    (RatInterval.point (143777/150000:ℚ)) (RatInterval.point (143777/150000:ℚ))
    (RatInterval.point (202177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight19Corner1 : MinorBoxPowers := ⟨⟨(8766113240321,8767599110435),(8766113240321,8767599110435)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(13268061220428,13281661922978),(13268061220428,13281661922978)⟩,⟨(198082338816355,198228562601743),(198429149620390,198575715262700)⟩⟩
private theorem minor310Cell1Weight19Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (32231671/500000000 : ℝ)≤minorWeight p (143777/150000 : ℝ) (202177/150000 : ℝ) (202177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (143777/150000:ℚ))
    (RatInterval.point_contains (202177/150000:ℚ)) (RatInterval.point_contains (202177/150000:ℚ))
  have h0 : (((32231671/500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight19Corner1.range
    (RatInterval.point (143777/150000:ℚ)) (RatInterval.point (202177/150000:ℚ))
    (RatInterval.point (202177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight19Corner2 : MinorBoxPowers := ⟨⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(8766113240321,8767599110435),(8766113240321,8767599110435)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(13268061220428,13281661922978),(13268061220428,13281661922978)⟩,⟨(198082338816355,198228562601743),(198429149620390,198575715262700)⟩⟩
private theorem minor310Cell1Weight19Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (32231671/500000000 : ℝ)≤minorWeight p (202177/150000 : ℝ) (143777/150000 : ℝ) (202177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (202177/150000:ℚ))
    (RatInterval.point_contains (143777/150000:ℚ)) (RatInterval.point_contains (202177/150000:ℚ))
  have h0 : (((32231671/500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight19Corner2.range
    (RatInterval.point (202177/150000:ℚ)) (RatInterval.point (143777/150000:ℚ))
    (RatInterval.point (202177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight19Corner3 : MinorBoxPowers := ⟨⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(25258297699983,25288474954431),(25258297699983,25288474954431)⟩,⟨(19330638515170,19376856520752),(19330638515170,19376856520752)⟩,⟨(299018756673729,299269946526528),(299618408468692,299870250516390)⟩⟩
private theorem minor310Cell1Weight19Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (32231671/500000000 : ℝ)≤minorWeight p (202177/150000 : ℝ) (202177/150000 : ℝ) (202177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (202177/150000:ℚ))
    (RatInterval.point_contains (202177/150000:ℚ)) (RatInterval.point_contains (202177/150000:ℚ))
  have h0 : (((32231671/500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight19Corner3.range
    (RatInterval.point (202177/150000:ℚ)) (RatInterval.point (202177/150000:ℚ))
    (RatInterval.point (202177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight19 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(143777/150000:ℚ), (202177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(143777/150000:ℚ), (202177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(143777/150000:ℚ), (202177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (32231671/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(143777/150000:ℚ), (202177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight19Corner0Sound p hp) (minor310Cell1Weight19Corner1Sound p hp) (minor310Cell1Weight19Corner2Sound p hp) (minor310Cell1Weight19Corner3Sound p hp)


private def minor310Cell1Weight20Corner0 : MinorBoxPowers := ⟨⟨(4183395326588,4188089940276),(4183395326588,4188089940276)⟩,⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(6722957080723,6732600803550),(6722957080723,6732600803550)⟩,⟨(45122419173527,45139224043639),(45155620147082,45172445592881)⟩⟩
private theorem minor310Cell1Weight20Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (131258519/1000000000 : ℝ)≤minorWeight p (113323/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (113323/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((131258519/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight20Corner0.range
    (RatInterval.point (113323/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight20Corner1 : MinorBoxPowers := ⟨⟨(4183395326588,4188089940276),(4183395326588,4188089940276)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(7941012456143,7947624432061),(7941012456143,7947624432061)⟩,⟨(60430693596240,60457563867610),(60472126297688,60499025238862)⟩⟩
private theorem minor310Cell1Weight20Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (131258519/1000000000 : ℝ)≤minorWeight p (113323/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (113323/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((131258519/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight20Corner1.range
    (RatInterval.point (113323/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight20Corner2 : MinorBoxPowers := ⟨⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(8546030512390,8550879312711),(8546030512390,8550879312711)⟩,⟨(58186097079946,58211424807359),(58214000203761,58239346977155)⟩⟩
private theorem minor310Cell1Weight20Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (131258519/1000000000 : ℝ)≤minorWeight p (140723/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (140723/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((131258519/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight20Corner2.range
    (RatInterval.point (140723/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight20Corner3 : MinorBoxPowers := ⟨⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(10094045276745,10094387623577),(10094045276745,10094387623577)⟩,⟨(75010915973421,75048277630075),(75046279050744,75083667066482)⟩⟩
private theorem minor310Cell1Weight20Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (131258519/1000000000 : ℝ)≤minorWeight p (140723/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (140723/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((131258519/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight20Corner3.range
    (RatInterval.point (140723/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight20 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(113323/150000:ℚ), (140723/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (131258519/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight20Corner0Sound p hp) (minor310Cell1Weight20Corner1Sound p hp) (minor310Cell1Weight20Corner2Sound p hp) (minor310Cell1Weight20Corner3Sound p hp)


private def minor310Cell1Weight21Corner0 : MinorBoxPowers := ⟨⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(8413371766303,8418620758468),(8413371766303,8418620758468)⟩,⟨(43130587975455,43146169660601),(43151757735176,43167352302918)⟩⟩
private theorem minor310Cell1Weight21Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1562443831/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (140723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140723/150000:ℚ))
  have h0 : (((1562443831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight21Corner1 : MinorBoxPowers := ⟨⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(9937693962964,9937918194849),(9937693962964,9937918194849)⟩,⟨(58186097079946,58211424807359),(58214000203761,58239346977155)⟩⟩
private theorem minor310Cell1Weight21Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1562443831/10000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (140723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140723/150000:ℚ))
  have h0 : (((1562443831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight21Corner2 : MinorBoxPowers := ⟨⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(7848171871849,7850619675809),(7848171871849,7850619675809)⟩,⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(9937693962964,9937918194849),(9937693962964,9937918194849)⟩,⟨(58186097079946,58211424807359),(58214000203761,58239346977155)⟩⟩
private theorem minor310Cell1Weight21Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1562443831/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (140723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140723/150000:ℚ))
  have h0 : (((1562443831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight21Corner3 : MinorBoxPowers := ⟨⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(12516758501725,12520379906530),(12516758501725,12520379906530)⟩,⟨(8200249212764,8202343557309),(8200249212764,8202343557309)⟩,⟨(11731401245049,11738190590496),(11731401245049,11738190590496)⟩,⟨(75010915973421,75048277630075),(75046279050744,75083667066482)⟩⟩
private theorem minor310Cell1Weight21Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1562443831/10000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (140723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140723/150000:ℚ))
  have h0 : (((1562443831/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight21 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(113323/150000:ℚ), (140723/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1562443831/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(113323/150000:ℚ), (140723/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight21Corner0Sound p hp) (minor310Cell1Weight21Corner1Sound p hp) (minor310Cell1Weight21Corner2Sound p hp) (minor310Cell1Weight21Corner3Sound p hp)


private theorem minor310Cell1Weight22First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (47927/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (47927/150000 : ℝ)
  have h2 : (⟨(47927/150000:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47927/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (289690206047/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(8437447002977/1250000000000:ℚ), (33832939817173/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) (right:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8437447002977/1250000000000:ℚ), (67955569840393/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18629882982573/2500000000000:ℚ), (18823692845789/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(144185561467/5000000000000:ℚ), (289690206047/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) (right:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1183475088521/10000000000000:ℚ), (595023683221/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1466589691277/200000000000:ℚ), (14822259258927/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1466589691277/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight22Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((47927/150000 : ℝ)^p+(37/20 : ℝ)^p) (47927/150000 : ℝ) := by
  let v0 : ℝ := (47927/150000 : ℝ)
  have h0 : (⟨(47927/150000:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47927/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(144185561467/5000000000000:ℚ), (289690206047/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) (right:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(8437447002977/1250000000000:ℚ), (33832939817173/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) (right:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(271151788587/40000000000:ℚ), (67955569840393/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18709473412503/2500000000000:ℚ), (18823692845789/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1183475088521/10000000000000:ℚ), (595023683221/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7364784628357/1000000000000:ℚ), (14822259258927/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7364784628357/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight22Data : MinorBoxPowers := ⟨⟨(288371122934,289690206047),(288371122934,289690206047)⟩,⟨(288371122934,289690206047),(288371122934,289690206047)⟩,⟨(67499576023816,67665879634346),(67499576023816,67665879634346)⟩,⟨(797898397911,805214674792),(797898397911,805214674792)⟩,⟨(249821601041992,250020356285321),(250862683841807,251062525371862)⟩⟩

private theorem minor310Cell1Weight22 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(8057897/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight22First p hp y hy)
  have boundY : minorWeight p (47927/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (47927/150000 : ℝ) (47927/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (47927/150000 : ℝ) y,minorWeight_swap p (47927/150000 : ℝ) (47927/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(47927/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (47927/150000:ℚ)) (RatInterval.point_contains (47927/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell1Weight22Data.range (RatInterval.point (47927/150000:ℚ)) (RatInterval.point (47927/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((8057897/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight23First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (47927/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (47927/150000 : ℝ)
  have h2 : (⟨(47927/150000:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47927/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(8437447002977/1250000000000:ℚ), (107949027310439/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) (right:=powerIntervalFromScaled (43/20:ℚ) (107619006772499,107949027310439)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8437447002977/1250000000000:ℚ), (107949027310441/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18629882982573/2500000000000:ℚ), (119607522259969/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(144185561467/5000000000000:ℚ), (289690206047/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) (right:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1183475088521/10000000000000:ℚ), (595023683221/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(1466589691277/200000000000:ℚ), (14803005896431/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (1466589691277/200000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight23Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((47927/150000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (47927/150000 : ℝ)
  have h0 : (⟨(47927/150000:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47927/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(144185561467/5000000000000:ℚ), (289690206047/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) (right:=powerIntervalFromScaled (47927/150000:ℚ) (288371122934,289690206047)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(144185561467/5000000000000:ℚ), (289690206049/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(318361719719/10000000000000:ℚ), (320976748303/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(8437447002977/1250000000000:ℚ), (33832939817173/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) (right:=powerIntervalFromScaled (37/20:ℚ) (67499576023816,67665879634346)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(13850913000087/500000000000:ℚ), (138985716768947/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-11106122872727/400000000000:ℚ), (-276697283253437/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-276697283253437/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight23Data : MinorBoxPowers := ⟨⟨(288371122934,289690206047),(288371122934,289690206047)⟩,⟨(67499576023816,67665879634346),(67499576023816,67665879634346)⟩,⟨(0,2),(0,2)⟩,⟨(5584702868102,5596460318310),(5584702868102,5596460318310)⟩,⟨(248048592900274,248245500623987),(249078575953712,249276556565800)⟩⟩

private theorem minor310Cell1Weight23 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(45123903/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (47927/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight23First p hp y hy)
  have boundY : minorWeight p (47927/150000 : ℝ) y (0 : ℝ)≤minorWeight p (47927/150000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (47927/150000 : ℝ) y,minorWeight_swap p (47927/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(47927/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (47927/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight23Data.range (RatInterval.point (47927/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((45123903/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell1Weight24Corner0 : MinorBoxPowers := ⟨⟨(7506491558242,7509262968928),(7506491558242,7509262968928)⟩,⟨(7506491558242,7509262968928),(7506491558242,7509262968928)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(8150546729289,8156566234400),(8150546729289,8156566234400)⟩,⟨(115960546232892,116030794191029),(116154378926848,116224792276269)⟩⟩
private theorem minor310Cell1Weight24Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (581899539/10000000000 : ℝ)≤minorWeight p (136777/150000 : ℝ) (136777/150000 : ℝ) (209177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (136777/150000:ℚ))
    (RatInterval.point_contains (136777/150000:ℚ)) (RatInterval.point_contains (209177/150000:ℚ))
  have h0 : (((581899539/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight24Corner0.range
    (RatInterval.point (136777/150000:ℚ)) (RatInterval.point (136777/150000:ℚ))
    (RatInterval.point (209177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight24Corner1 : MinorBoxPowers := ⟨⟨(7506491558242,7509262968928),(7506491558242,7509262968928)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(13037559769031,13050095515548),(13037559769031,13050095515548)⟩,⟨(223186746551559,223358088590359),(223642903060749,223814708221316)⟩⟩
private theorem minor310Cell1Weight24Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (581899539/10000000000 : ℝ)≤minorWeight p (136777/150000 : ℝ) (209177/150000 : ℝ) (209177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (136777/150000:ℚ))
    (RatInterval.point_contains (209177/150000:ℚ)) (RatInterval.point_contains (209177/150000:ℚ))
  have h0 : (((581899539/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight24Corner1.range
    (RatInterval.point (136777/150000:ℚ)) (RatInterval.point (209177/150000:ℚ))
    (RatInterval.point (209177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight24Corner2 : MinorBoxPowers := ⟨⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(7506491558242,7509262968928),(7506491558242,7509262968928)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(13037559769031,13050095515548),(13037559769031,13050095515548)⟩,⟨(223186746551559,223358088590359),(223642903060749,223814708221316)⟩⟩
private theorem minor310Cell1Weight24Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (581899539/10000000000 : ℝ)≤minorWeight p (209177/150000 : ℝ) (136777/150000 : ℝ) (209177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209177/150000:ℚ))
    (RatInterval.point_contains (136777/150000:ℚ)) (RatInterval.point_contains (209177/150000:ℚ))
  have h0 : (((581899539/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight24Corner2.range
    (RatInterval.point (209177/150000:ℚ)) (RatInterval.point (136777/150000:ℚ))
    (RatInterval.point (209177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight24Corner3 : MinorBoxPowers := ⟨⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(28072944746695,28110311718224),(28072944746695,28110311718224)⟩,⟨(20839402249225,20894916454240),(20839402249225,20894916454240)⟩,⟨(357013004339448,357328564872959),(357810685025149,358127148138771)⟩⟩
private theorem minor310Cell1Weight24Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (581899539/10000000000 : ℝ)≤minorWeight p (209177/150000 : ℝ) (209177/150000 : ℝ) (209177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209177/150000:ℚ))
    (RatInterval.point_contains (209177/150000:ℚ)) (RatInterval.point_contains (209177/150000:ℚ))
  have h0 : (((581899539/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight24Corner3.range
    (RatInterval.point (209177/150000:ℚ)) (RatInterval.point (209177/150000:ℚ))
    (RatInterval.point (209177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight24 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(136777/150000:ℚ), (209177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(136777/150000:ℚ), (209177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(136777/150000:ℚ), (209177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (581899539/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(136777/150000:ℚ), (209177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight24Corner0Sound p hp) (minor310Cell1Weight24Corner1Sound p hp) (minor310Cell1Weight24Corner2Sound p hp) (minor310Cell1Weight24Corner3Sound p hp)


private def minor310Cell1Weight25Corner0 : MinorBoxPowers := ⟨⟨(3903175720184,3907904562611),(3903175720184,3907904562611)⟩,⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(6441079796670,6451316657430),(6441079796670,6451316657430)⟩,⟨(44756245108825,44772823451049),(44793286992713,44809888216744)⟩⟩
private theorem minor310Cell1Weight25Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (310306419/2500000000 : ℝ)≤minorWeight p (36941/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36941/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((310306419/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight25Corner0.range
    (RatInterval.point (36941/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight25Corner1 : MinorBoxPowers := ⟨⟨(3903175720184,3907904562611),(3903175720184,3907904562611)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(7867004101018,7873820610080),(7867004101018,7873820610080)⟩,⟨(63303434460193,63332308936279),(63352024008653,63380932665338)⟩⟩
private theorem minor310Cell1Weight25Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (310306419/2500000000 : ℝ)≤minorWeight p (36941/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36941/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((310306419/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight25Corner1.range
    (RatInterval.point (36941/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight25Corner2 : MinorBoxPowers := ⟨⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(8557972622195,8562785031377),(8557972622195,8562785031377)⟩,⟨(60329632491826,60356432862349),(60360575485903,60387397254297)⟩⟩
private theorem minor310Cell1Weight25Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (310306419/2500000000 : ℝ)≤minorWeight p (47741/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47741/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((310306419/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight25Corner2.range
    (RatInterval.point (47741/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight25Corner3 : MinorBoxPowers := ⟨⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(10450864039060,10452534022329),(10450864039060,10452534022329)⟩,⟨(81018190700606,81060087697148),(81059653246516,81101581938765)⟩⟩
private theorem minor310Cell1Weight25Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (310306419/2500000000 : ℝ)≤minorWeight p (47741/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47741/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((310306419/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight25Corner3.range
    (RatInterval.point (47741/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight25 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36941/50000:ℚ), (47741/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (310306419/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight25Corner0Sound p hp) (minor310Cell1Weight25Corner1Sound p hp) (minor310Cell1Weight25Corner2Sound p hp) (minor310Cell1Weight25Corner3Sound p hp)


private def minor310Cell1Weight26Corner0 : MinorBoxPowers := ⟨⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(8114013489547,8120137704579),(8114013489547,8120137704579)⟩,⟨(42176902124849,42191906140708),(42198604959321,42213622062242)⟩⟩
private theorem minor310Cell1Weight26Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1491448913/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (47741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47741/50000:ℚ))
  have h0 : (((1491448913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight26Corner1 : MinorBoxPowers := ⟨⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(9910291350681,9910613756862),(9910291350681,9910613756862)⟩,⟨(60329632491826,60356432862349),(60360575485903,60387397254297)⟩⟩
private theorem minor310Cell1Weight26Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1491448913/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (47741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47741/50000:ℚ))
  have h0 : (((1491448913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight26Corner2 : MinorBoxPowers := ⟨⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(7459344197710,7462158711836),(7459344197710,7462158711836)⟩,⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(9910291350681,9910613756862),(9910291350681,9910613756862)⟩,⟨(60329632491826,60356432862349),(60360575485903,60387397254297)⟩⟩
private theorem minor310Cell1Weight26Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1491448913/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (47741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47741/50000:ℚ))
  have h0 : (((1491448913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight26Corner3 : MinorBoxPowers := ⟨⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(13066878400621,13071383470963),(13066878400621,13071383470963)⟩,⟨(8661558535777,8663160463768),(8661558535777,8663160463768)⟩,⟨(12095886622993,12104228663403),(12095886622993,12104228663403)⟩,⟨(81018190700606,81060087697148),(81059653246516,81101581938765)⟩⟩
private theorem minor310Cell1Weight26Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1491448913/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (47741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47741/50000:ℚ))
  have h0 : (((1491448913/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight26 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36941/50000:ℚ), (47741/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1491448913/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36941/50000:ℚ), (47741/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight26Corner0Sound p hp) (minor310Cell1Weight26Corner1Sound p hp) (minor310Cell1Weight26Corner2Sound p hp) (minor310Cell1Weight26Corner3Sound p hp)


private theorem minor310Cell1Weight27First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (17559/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (17559/50000 : ℝ)
  have h2 : (⟨(17559/50000:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17559/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (97110106121/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64159591226079/10000000000000:ℚ), (64313459857301/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) (right:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64159591226079/10000000000000:ℚ), (12940380056357/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70832188713591/10000000000000:ℚ), (35844852756109/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(3094543031/80000000000:ℚ), (97110106121/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) (right:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1587500574903/10000000000000:ℚ), (1595713263781/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6923647544981/1000000000000:ℚ), (14020440987463/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6923647544981/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight27Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17559/50000 : ℝ)^p+(91/50 : ℝ)^p) (17559/50000 : ℝ) := by
  let v0 : ℝ := (17559/50000 : ℝ)
  have h0 : (⟨(17559/50000:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17559/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(3094543031/80000000000:ℚ), (97110106121/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) (right:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(64159591226079/10000000000000:ℚ), (64313459857301/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) (right:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32273204552477/5000000000000:ℚ), (12940380056357/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71259235651869/10000000000000:ℚ), (35844852756109/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1587500574903/10000000000000:ℚ), (1595713263781/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8707940298511/1250000000000:ℚ), (14020440987463/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8707940298511/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight27Data : MinorBoxPowers := ⟨⟨(386817878875,388440424484),(386817878875,388440424484)⟩,⟨(386817878875,388440424484),(386817878875,388440424484)⟩,⟨(64159591226079,64313459857301),(64159591226079,64313459857301)⟩,⟨(983770918867,992041275567),(983770918867,992041275567)⟩,⟨(230773314776900,230952388851167),(231710958581752,231890992604128)⟩⟩

private theorem minor310Cell1Weight27 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(8597539/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight27First p hp y hy)
  have boundY : minorWeight p (17559/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (17559/50000 : ℝ) (17559/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (17559/50000 : ℝ) y,minorWeight_swap p (17559/50000 : ℝ) (17559/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17559/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (17559/50000:ℚ)) (RatInterval.point_contains (17559/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell1Weight27Data.range (RatInterval.point (17559/50000:ℚ)) (RatInterval.point (17559/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((8597539/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight28First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (17559/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (17559/50000 : ℝ)
  have h2 : (⟨(17559/50000:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17559/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(64159591226079/10000000000000:ℚ), (112699705745849/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) (right:=powerIntervalFromScaled (109/50:ℚ) (112348934022976,112699705745849)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64159591226079/10000000000000:ℚ), (112699705745851/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70832188713591/10000000000000:ℚ), (124871273966403/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(3094543031/80000000000:ℚ), (97110106121/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) (right:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1587500574903/10000000000000:ℚ), (1595713263781/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6923647544981/1000000000000:ℚ), (246567546783/20000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6923647544981/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight28Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17559/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (17559/50000 : ℝ)
  have h0 : (⟨(17559/50000:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17559/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3094543031/80000000000:ℚ), (97110106121/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) (right:=powerIntervalFromScaled (17559/50000:ℚ) (386817878875,388440424484)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(3094543031/80000000000:ℚ), (194220212243/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(213523469139/5000000000000:ℚ), (430391990331/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(64159591226079/10000000000000:ℚ), (64313459857301/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) (right:=powerIntervalFromScaled (91/50:ℚ) (64159591226079,64313459857301)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(65827740597957/2500000000000:ℚ), (264199693093793/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-52754529231103/2000000000000:ℚ), (-262880570401497/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-262880570401497/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight28Data : MinorBoxPowers := ⟨⟨(386817878875,388440424484),(386817878875,388440424484)⟩,⟨(64159591226079,64313459857301),(64159591226079,64313459857301)⟩,⟨(0,2),(0,2)⟩,⟨(6089842882771,6100756388668),(6089842882771,6100756388668)⟩,⟨(228471363541752,228648084911693),(229395570093162,229573235360323)⟩⟩

private theorem minor310Cell1Weight28 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(8344531/312500000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17559/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight28First p hp y hy)
  have boundY : minorWeight p (17559/50000 : ℝ) y (0 : ℝ)≤minorWeight p (17559/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (17559/50000 : ℝ) y,minorWeight_swap p (17559/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(17559/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (17559/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight28Data.range (RatInterval.point (17559/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((8344531/312500000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight29Corner0 : MinorBoxPowers := ⟨⟨(6375685901340,6379380219949),(6375685901340,6379380219949)⟩,⟨(6375685901340,6379380219949),(6375685901340,6379380219949)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(7254841703212,7263251609873),(7254841703212,7263251609873)⟩,⟨(119405428539435,119478627726824),(119647135024813,119720542213291)⟩⟩
private theorem minor310Cell1Weight29Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (503075541/10000000000 : ℝ)≤minorWeight p (43259/50000 : ℝ) (43259/50000 : ℝ) (72059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (43259/50000:ℚ))
    (RatInterval.point_contains (43259/50000:ℚ)) (RatInterval.point_contains (72059/50000:ℚ))
  have h0 : (((503075541/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight29Corner0.range
    (RatInterval.point (43259/50000:ℚ)) (RatInterval.point (43259/50000:ℚ))
    (RatInterval.point (72059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight29Corner1 : MinorBoxPowers := ⟨⟨(6375685901340,6379380219949),(6375685901340,6379380219949)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(12758231159743,12769496265408),(12758231159743,12769496265408)⟩,⟨(252816213258339,253018096021190),(253402183988387,253604679758379)⟩⟩
private theorem minor310Cell1Weight29Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (503075541/10000000000 : ℝ)≤minorWeight p (43259/50000 : ℝ) (72059/50000 : ℝ) (72059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (43259/50000:ℚ))
    (RatInterval.point_contains (72059/50000:ℚ)) (RatInterval.point_contains (72059/50000:ℚ))
  have h0 : (((503075541/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight29Corner1.range
    (RatInterval.point (43259/50000:ℚ)) (RatInterval.point (72059/50000:ℚ))
    (RatInterval.point (72059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight29Corner2 : MinorBoxPowers := ⟨⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(6375685901340,6379380219949),(6375685901340,6379380219949)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(12758231159743,12769496265408),(12758231159743,12769496265408)⟩,⟨(252816213258339,253018096021190),(253402183988387,253604679758379)⟩⟩
private theorem minor310Cell1Weight29Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (503075541/10000000000 : ℝ)≤minorWeight p (72059/50000 : ℝ) (43259/50000 : ℝ) (72059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72059/50000:ℚ))
    (RatInterval.point_contains (43259/50000:ℚ)) (RatInterval.point_contains (72059/50000:ℚ))
  have h0 : (((503075541/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight29Corner2.range
    (RatInterval.point (72059/50000:ℚ)) (RatInterval.point (43259/50000:ℚ))
    (RatInterval.point (72059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight29Corner3 : MinorBoxPowers := ⟨⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(31092910392566,31138396768113),(31092910392566,31138396768113)⟩,⟨(22410412177413,22476029325356),(22410412177413,22476029325356)⟩,⟨(423774957455377,424167497268834),(424815643543837,425209405066145)⟩⟩
private theorem minor310Cell1Weight29Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (503075541/10000000000 : ℝ)≤minorWeight p (72059/50000 : ℝ) (72059/50000 : ℝ) (72059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72059/50000:ℚ))
    (RatInterval.point_contains (72059/50000:ℚ)) (RatInterval.point_contains (72059/50000:ℚ))
  have h0 : (((503075541/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight29Corner3.range
    (RatInterval.point (72059/50000:ℚ)) (RatInterval.point (72059/50000:ℚ))
    (RatInterval.point (72059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight29 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(43259/50000:ℚ), (72059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(43259/50000:ℚ), (72059/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(43259/50000:ℚ), (72059/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (503075541/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(43259/50000:ℚ), (72059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight29Corner0Sound p hp) (minor310Cell1Weight29Corner1Sound p hp) (minor310Cell1Weight29Corner2Sound p hp) (minor310Cell1Weight29Corner3Sound p hp)


private def minor310Cell1Weight30Corner0 : MinorBoxPowers := ⟨⟨(3635969554458,3640706929080),(3635969554458,3640706929080)⟩,⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(6165684823038,6176458260966),(6165684823038,6176458260966)⟩,⟨(44521420142898,44537853603794),(44562307439464,44578766104859)⟩⟩
private theorem minor310Cell1Weight30Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1171417303/10000000000 : ℝ)≤minorWeight p (108323/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (108323/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1171417303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight30Corner0.range
    (RatInterval.point (108323/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight30Corner1 : MinorBoxPowers := ⟨⟨(3635969554458,3640706929080),(3635969554458,3640706929080)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(7787656757338,7794689769642),(7787656757338,7794689769642)⟩,⟨(66393179881085,66424245913845),(66449529827497,66480636164590)⟩⟩
private theorem minor310Cell1Weight30Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1171417303/10000000000 : ℝ)≤minorWeight p (108323/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (108323/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1171417303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight30Corner1.range
    (RatInterval.point (108323/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight30Corner2 : MinorBoxPowers := ⟨⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(8564459238923,8569251856325),(8564459238923,8569251856325)⟩,⟨(62668869788467,62697298725736),(62702849388037,62731302142847)⟩⟩
private theorem minor310Cell1Weight30Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1171417303/10000000000 : ℝ)≤minorWeight p (145723/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145723/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1171417303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight30Corner2.range
    (RatInterval.point (145723/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight30Corner3 : MinorBoxPowers := ⟨⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(10814395071703,10817463230644),(10814395071703,10817463230644)⟩,⟨(87410824232090,87457668414194),(87458967356693,87505849245881)⟩⟩
private theorem minor310Cell1Weight30Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1171417303/10000000000 : ℝ)≤minorWeight p (145723/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145723/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1171417303/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight30Corner3.range
    (RatInterval.point (145723/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight30 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(108323/150000:ℚ), (145723/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1171417303/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight30Corner0Sound p hp) (minor310Cell1Weight30Corner1Sound p hp) (minor310Cell1Weight30Corner2Sound p hp) (minor310Cell1Weight30Corner3Sound p hp)


private def minor310Cell1Weight31Corner0 : MinorBoxPowers := ⟨⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(7820595905994,7827539393826),(7820595905994,7827539393826)⟩,⟨(41362323188138,41376838012882),(41384197165722,41398725075284)⟩⟩
private theorem minor310Cell1Weight31Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (28492911/200000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (145723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145723/150000:ℚ))
  have h0 : (((28492911/200000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight31Corner1 : MinorBoxPowers := ⟨⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(9877915965823,9878354010764),(9877915965823,9878354010764)⟩,⟨(62668869788467,62697298725736),(62702849388037,62731302142847)⟩⟩
private theorem minor310Cell1Weight31Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (28492911/200000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (145723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145723/150000:ℚ))
  have h0 : (((28492911/200000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight31Corner2 : MinorBoxPowers := ⟨⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(7083795150648,7086939113936),(7083795150648,7086939113936)⟩,⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(9877915965823,9878354010764),(9877915965823,9878354010764)⟩,⟨(62668869788467,62697298725736),(62702849388037,62731302142847)⟩⟩
private theorem minor310Cell1Weight31Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (28492911/200000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (145723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145723/150000:ℚ))
  have h0 : (((28492911/200000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight31Corner3 : MinorBoxPowers := ⟨⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(13633159350742,13638605267619),(13633159350742,13638605267619)⟩,⟨(9140158196090,9141215873571),(9140158196090,9141215873571)⟩,⟨(12466481872825,12476443611298),(12466481872825,12476443611298)⟩,⟨(87410824232090,87457668414194),(87458967356693,87505849245881)⟩⟩
private theorem minor310Cell1Weight31Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (28492911/200000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (145723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145723/150000:ℚ))
  have h0 : (((28492911/200000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight31 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(108323/150000:ℚ), (145723/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (28492911/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(108323/150000:ℚ), (145723/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight31Corner0Sound p hp) (minor310Cell1Weight31Corner1Sound p hp) (minor310Cell1Weight31Corner2Sound p hp) (minor310Cell1Weight31Corner3Sound p hp)


private theorem minor310Cell1Weight32First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (57427/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (57427/150000 : ℝ)
  have h2 : (⟨(57427/150000:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57427/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (101563858719/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15233363901557/2500000000000:ℚ), (1526888165311/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) (right:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15233363901557/2500000000000:ℚ), (12316669181207/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2690821399571/400000000000:ℚ), (68234347263887/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(101174552499/2000000000000:ℚ), (101563858719/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) (right:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2076101817279/10000000000000:ℚ), (2086121658089/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32592206665593/5000000000000:ℚ), (4134890340413/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32592206665593/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight32Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((57427/150000 : ℝ)^p+(179/100 : ℝ)^p) (57427/150000 : ℝ) := by
  let v0 : ℝ := (57427/150000 : ℝ)
  have h0 : (⟨(57427/150000:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57427/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(101174552499/2000000000000:ℚ), (101563858719/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) (right:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15233363901557/2500000000000:ℚ), (1526888165311/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) (right:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61439328368723/10000000000000:ℚ), (12316669181207/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6782901851907/1000000000000:ℚ), (68234347263887/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2076101817279/10000000000000:ℚ), (2086121658089/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65742896860981/10000000000000:ℚ), (4134890340413/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65742896860981/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight32Data : MinorBoxPowers := ⟨⟨(505872762495,507819293595),(505872762495,507819293595)⟩,⟨(505872762495,507819293595),(505872762495,507819293595)⟩,⟨(60933455606228,61075526612440),(60933455606228,61075526612440)⟩,⟨(1191195687048,1200380449084),(1191195687048,1200380449084)⟩,⟨(213234869868516,213396166305094),(214078578291453,214240721998508)⟩⟩

private theorem minor310Cell1Weight32 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(7036727/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight32First p hp y hy)
  have boundY : minorWeight p (57427/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (57427/150000 : ℝ) (57427/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (57427/150000 : ℝ) y,minorWeight_swap p (57427/150000 : ℝ) (57427/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(57427/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (57427/150000:ℚ)) (RatInterval.point_contains (57427/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell1Weight32Data.range (RatInterval.point (57427/150000:ℚ)) (RatInterval.point (57427/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((7036727/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight33First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (57427/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (57427/150000 : ℝ)
  have h2 : (⟨(57427/150000:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57427/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15233363901557/2500000000000:ℚ), (58795107796317/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) (right:=powerIntervalFromScaled (221/100:ℚ) (117217813884947,117590215592634)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15233363901557/2500000000000:ℚ), (29397553898159/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(2690821399571/400000000000:ℚ), (130289958876641/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(101174552499/2000000000000:ℚ), (101563858719/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) (right:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2076101817279/10000000000000:ℚ), (2086121658089/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(32592206665593/5000000000000:ℚ), (64106928529681/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (32592206665593/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight33Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((57427/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (57427/150000 : ℝ)
  have h0 : (⟨(57427/150000:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57427/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(101174552499/2000000000000:ℚ), (101563858719/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) (right:=powerIntervalFromScaled (57427/150000:ℚ) (505872762495,507819293595)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(101174552499/2000000000000:ℚ), (507819293597/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(279241764897/5000000000000:ℚ), (281331888653/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15233363901557/2500000000000:ℚ), (1526888165311/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) (right:=powerIntervalFromScaled (179/100:ℚ) (60933455606228,61075526612440)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(250070901807959/10000000000000:ℚ), (980071341109/39062500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-25033977979411/1000000000000:ℚ), (-249508238030653/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-249508238030653/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight33Data : MinorBoxPowers := ⟨⟨(505872762495,507819293595),(505872762495,507819293595)⟩,⟨(60933455606228,61075526612440),(60933455606228,61075526612440)⟩,⟨(0,2),(0,2)⟩,⟨(6578891355567,6588843662065),(6578891355567,6588843662065)⟩,⟨(210321226651024,210479603513969),(211149066043710,211308271421577)⟩⟩

private theorem minor310Cell1Weight33 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(313275259/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (57427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight33First p hp y hy)
  have boundY : minorWeight p (57427/150000 : ℝ) y (0 : ℝ)≤minorWeight p (57427/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (57427/150000 : ℝ) y,minorWeight_swap p (57427/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(57427/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (57427/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight33Data.range (RatInterval.point (57427/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((313275259/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight34Corner0 : MinorBoxPowers := ⟨⟨(5366412553887,5370713107321),(5366412553887,5370713107321)⟩,⟨(5366412553887,5370713107321),(5366412553887,5370713107321)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(6416010713439,6426298201650),(6416010713439,6426298201650)⟩,⟨(125006162621065,125084212123670),(125300482994367,125378789123893)⟩⟩
private theorem minor310Cell1Weight34Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (430926113/10000000000 : ℝ)≤minorWeight p (122777/150000 : ℝ) (122777/150000 : ℝ) (223177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (122777/150000:ℚ))
    (RatInterval.point_contains (122777/150000:ℚ)) (RatInterval.point_contains (223177/150000:ℚ))
  have h0 : (((430926113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight34Corner0.range
    (RatInterval.point (122777/150000:ℚ)) (RatInterval.point (122777/150000:ℚ))
    (RatInterval.point (223177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight34Corner1 : MinorBoxPowers := ⟨⟨(5366412553887,5370713107321),(5366412553887,5370713107321)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(12430387399669,12440189604471),(12430387399669,12440189604471)⟩,⟨(287478027893643,287716724467169),(288218016574637,288457510823239)⟩⟩
private theorem minor310Cell1Weight34Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (430926113/10000000000 : ℝ)≤minorWeight p (122777/150000 : ℝ) (223177/150000 : ℝ) (223177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (122777/150000:ℚ))
    (RatInterval.point_contains (223177/150000:ℚ)) (RatInterval.point_contains (223177/150000:ℚ))
  have h0 : (((430926113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight34Corner1.range
    (RatInterval.point (122777/150000:ℚ)) (RatInterval.point (223177/150000:ℚ))
    (RatInterval.point (223177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight34Corner2 : MinorBoxPowers := ⟨⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(5366412553887,5370713107321),(5366412553887,5370713107321)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(12430387399669,12440189604471),(12430387399669,12440189604471)⟩,⟨(287478027893643,287716724467169),(288218016574637,288457510823239)⟩⟩
private theorem minor310Cell1Weight34Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (430926113/10000000000 : ℝ)≤minorWeight p (223177/150000 : ℝ) (122777/150000 : ℝ) (223177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (223177/150000:ℚ))
    (RatInterval.point_contains (122777/150000:ℚ)) (RatInterval.point_contains (223177/150000:ℚ))
  have h0 : (((430926113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight34Corner2.range
    (RatInterval.point (223177/150000:ℚ)) (RatInterval.point (122777/150000:ℚ))
    (RatInterval.point (223177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight34Corner3 : MinorBoxPowers := ⟨⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(34325793014397,34380391043260),(34325793014397,34380391043260)⟩,⟨(24044096003240,24120645102874),(24044096003240,24120645102874)⟩,⟨(500280698295717,500764642648715),(501616535115219,502102102556425)⟩⟩
private theorem minor310Cell1Weight34Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (430926113/10000000000 : ℝ)≤minorWeight p (223177/150000 : ℝ) (223177/150000 : ℝ) (223177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (223177/150000:ℚ))
    (RatInterval.point_contains (223177/150000:ℚ)) (RatInterval.point_contains (223177/150000:ℚ))
  have h0 : (((430926113/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight34Corner3.range
    (RatInterval.point (223177/150000:ℚ)) (RatInterval.point (223177/150000:ℚ))
    (RatInterval.point (223177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight34 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(122777/150000:ℚ), (223177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(122777/150000:ℚ), (223177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(122777/150000:ℚ), (223177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (430926113/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(122777/150000:ℚ), (223177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight34Corner0Sound p hp) (minor310Cell1Weight34Corner1Sound p hp) (minor310Cell1Weight34Corner2Sound p hp) (minor310Cell1Weight34Corner3Sound p hp)


private def minor310Cell1Weight35Corner0 : MinorBoxPowers := ⟨⟨(3381451962834,3386173970292),(3381451962834,3386173970292)⟩,⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(5896745746852,5908000406808),(5896745746852,5908000406808)⟩,⟨(44416128778136,44432497376157),(44460895374297,44477291542452)⟩⟩
private theorem minor310Cell1Weight35Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (137932423/1250000000 : ℝ)≤minorWeight p (105823/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105823/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((137932423/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight35Corner0.range
    (RatInterval.point (105823/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight35Corner1 : MinorBoxPowers := ⟨⟨(3381451962834,3386173970292),(3381451962834,3386173970292)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(7702987105143,7710247931964),(7702987105143,7710247931964)⟩,⟨(69709345231469,69742802953313),(69774113038639,69807617867007)⟩⟩
private theorem minor310Cell1Weight35Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (137932423/1250000000 : ℝ)≤minorWeight p (105823/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105823/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((137932423/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight35Corner1.range
    (RatInterval.point (105823/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight35Corner2 : MinorBoxPowers := ⟨⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(8565489152983,8570278626314),(8565489152983,8570278626314)⟩,⟨(65212284568669,65242508701860),(65249303215486,65279553660709)⟩⟩
private theorem minor310Cell1Weight35Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (137932423/1250000000 : ℝ)≤minorWeight p (148223/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (148223/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((137932423/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight35Corner2.range
    (RatInterval.point (148223/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight35Corner3 : MinorBoxPowers := ⟨⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(11184659530276,11189197453513),(11184659530276,11189197453513)⟩,⟨(94207503152709,94259733946622),(94262944370449,94315219614508)⟩⟩
private theorem minor310Cell1Weight35Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (137932423/1250000000 : ℝ)≤minorWeight p (148223/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (148223/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((137932423/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight35Corner3.range
    (RatInterval.point (148223/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight35 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105823/150000:ℚ), (148223/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (137932423/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight35Corner0Sound p hp) (minor310Cell1Weight35Corner1Sound p hp) (minor310Cell1Weight35Corner2Sound p hp) (minor310Cell1Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell1Weight36Corner0 : MinorBoxPowers := ⟨⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(7533097725372,7540805516196),(7533097725372,7540805516196)⟩,⟨(40683334675166,40697444765007),(40705030829257,40719153808761)⟩⟩
private theorem minor310Cell1Weight36Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1361731907/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (148223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (148223/150000:ℚ))
  have h0 : (((1361731907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (148223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight36Corner1 : MinorBoxPowers := ⟨⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(9840572602490,9841143556727),(9840572602490,9841143556727)⟩,⟨(65212284568669,65242508701860),(65249303215486,65279553660709)⟩⟩
private theorem minor310Cell1Weight36Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1361731907/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (148223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (148223/150000:ℚ))
  have h0 : (((1361731907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (148223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight36Corner2 : MinorBoxPowers := ⟨⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(6721282431449,6724720127058),(6721282431449,6724720127058)⟩,⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(9840572602490,9841143556727),(9840572602490,9841143556727)⟩,⟨(65212284568669,65242508701860),(65249303215486,65279553660709)⟩⟩
private theorem minor310Cell1Weight36Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1361731907/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (148223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (148223/150000:ℚ))
  have h0 : (((1361731907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (148223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight36Corner3 : MinorBoxPowers := ⟨⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(14215847055634,14222292769525),(14215847055634,14222292769525)⟩,⟨(9636382908695,9636842282073),(9636382908695,9636842282073)⟩,⟨(12843204389249,12854853697006),(12843204389249,12854853697006)⟩,⟨(94207503152709,94259733946622),(94262944370449,94315219614508)⟩⟩
private theorem minor310Cell1Weight36Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1361731907/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (148223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (148223/150000:ℚ))
  have h0 : (((1361731907/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (148223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight36 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105823/150000:ℚ), (148223/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1361731907/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105823/150000:ℚ), (148223/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight36Corner0Sound p hp) (minor310Cell1Weight36Corner1Sound p hp) (minor310Cell1Weight36Corner2Sound p hp) (minor310Cell1Weight36Corner3Sound p hp)


private theorem minor310Cell1Weight37First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (62177/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (62177/150000 : ℝ)
  have h2 : (⟨(62177/150000:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62177/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (64988949757/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(5781909915391/1000000000000:ℚ), (14487497707149/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) (right:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5781909915391/1000000000000:ℚ), (29299940163083/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15958071366479/2500000000000:ℚ), (4058041712587/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(323802111941/5000000000000:ℚ), (64988949757/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) (right:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2657767734811/10000000000000:ℚ), (1334873028009/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30581269704949/5000000000000:ℚ), (62270899666581/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30581269704949/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight37Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((62177/150000 : ℝ)^p+(44/25 : ℝ)^p) (62177/150000 : ℝ) := by
  let v0 : ℝ := (62177/150000 : ℝ)
  have h0 : (⟨(62177/150000:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62177/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(323802111941/5000000000000:ℚ), (64988949757/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) (right:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(5781909915391/1000000000000:ℚ), (14487497707149/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) (right:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(456771120139/78125000000:ℚ), (29299940163083/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32273620264541/5000000000000:ℚ), (4058041712587/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2657767734811/10000000000000:ℚ), (1334873028009/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(7734686809133/1250000000000:ℚ), (62270899666581/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (7734686809133/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight37Data : MinorBoxPowers := ⟨⟨(647604223882,649889497570),(647604223882,649889497570)⟩,⟨(647604223882,649889497570),(647604223882,649889497570)⟩,⟨(57819099153910,57949990828596),(57819099153910,57949990828596)⟩,⟨(1420578791125,1430622392445),(1420578791125,1430622392445)⟩,⟨(197139161598646,197284456439721),(197897712682053,198043754539774)⟩⟩

private theorem minor310Cell1Weight37 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(72569163/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight37First p hp y hy)
  have boundY : minorWeight p (62177/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (62177/150000 : ℝ) (62177/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (62177/150000 : ℝ) y,minorWeight_swap p (62177/150000 : ℝ) (62177/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(62177/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (62177/150000:ℚ)) (RatInterval.point_contains (62177/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell1Weight37Data.range (RatInterval.point (62177/150000:ℚ)) (RatInterval.point (62177/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((72569163/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight38First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (62177/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (62177/150000 : ℝ)
  have h2 : (⟨(62177/150000:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62177/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(5781909915391/1000000000000:ℚ), (30655672632461/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) (right:=powerIntervalFromScaled (56/25:ℚ) (122227758915878,122622690529844)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(5781909915391/1000000000000:ℚ), (61311345264923/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(15958071366479/2500000000000:ℚ), (13586594110707/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(323802111941/5000000000000:ℚ), (64988949757/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) (right:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2657767734811/10000000000000:ℚ), (1334873028009/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30581269704949/5000000000000:ℚ), (133208173372259/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30581269704949/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight38Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((62177/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (62177/150000 : ℝ)
  have h0 : (⟨(62177/150000:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62177/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(323802111941/5000000000000:ℚ), (64988949757/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) (right:=powerIntervalFromScaled (62177/150000:ℚ) (647604223882,649889497570)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(323802111941/5000000000000:ℚ), (162472374393/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(142991012633/2000000000000:ℚ), (72007756331/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(5781909915391/1000000000000:ℚ), (14487497707149/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) (right:=powerIntervalFromScaled (44/25:ℚ) (57819099153910,57949990828596)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(118644791463823/5000000000000:ℚ), (238058562323873/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-59335901815177/2500000000000:ℚ), (-14785594085271/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-14785594085271/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight38Data : MinorBoxPowers := ⟨⟨(647604223882,649889497570),(647604223882,649889497570)⟩,⟨(57819099153910,57949990828596),(57819099153910,57949990828596)⟩,⟨(0,2),(0,2)⟩,⟨(7051162105505,7060061667322),(7051162105505,7060061667322)⟩,⟨(193529039937299,193670789494677),(194269243070837,194411718189719)⟩⟩

private theorem minor310Cell1Weight38 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(364806319/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight38First p hp y hy)
  have boundY : minorWeight p (62177/150000 : ℝ) y (0 : ℝ)≤minorWeight p (62177/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (62177/150000 : ℝ) y,minorWeight_swap p (62177/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(62177/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (62177/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight38Data.range (RatInterval.point (62177/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((364806319/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight39Corner0 : MinorBoxPowers := ⟨⟨(4471430144888,4476064398472),(4471430144888,4476064398472)⟩,⟨(4471430144888,4476064398472),(4471430144888,4476064398472)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(5633376386127,5645059459518),(5633376386127,5645059459518)⟩,⟨(132845765096955,132930707476503),(133199143824532,133284399655518)⟩⟩
private theorem minor310Cell1Weight39Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (366473443/10000000000 : ℝ)≤minorWeight p (115777/150000 : ℝ) (115777/150000 : ℝ) (230177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (115777/150000:ℚ))
    (RatInterval.point_contains (115777/150000:ℚ)) (RatInterval.point_contains (230177/150000:ℚ))
  have h0 : (((366473443/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight39Corner0.range
    (RatInterval.point (115777/150000:ℚ)) (RatInterval.point (115777/150000:ℚ))
    (RatInterval.point (230177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight39Corner1 : MinorBoxPowers := ⟨⟨(4471430144888,4476064398472),(4471430144888,4476064398472)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(12054407702094,12062571005675),(12054407702094,12062571005675)⟩,⟨(327723808263815,328006541710868),(328646152797729,328929910415906)⟩⟩
private theorem minor310Cell1Weight39Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (366473443/10000000000 : ℝ)≤minorWeight p (115777/150000 : ℝ) (230177/150000 : ℝ) (230177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (115777/150000:ℚ))
    (RatInterval.point_contains (230177/150000:ℚ)) (RatInterval.point_contains (230177/150000:ℚ))
  have h0 : (((366473443/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight39Corner1.range
    (RatInterval.point (115777/150000:ℚ)) (RatInterval.point (230177/150000:ℚ))
    (RatInterval.point (230177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight39Corner2 : MinorBoxPowers := ⟨⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(4471430144888,4476064398472),(4471430144888,4476064398472)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(12054407702094,12062571005675),(12054407702094,12062571005675)⟩,⟨(327723808263815,328006541710868),(328646152797729,328929910415906)⟩⟩
private theorem minor310Cell1Weight39Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (366473443/10000000000 : ℝ)≤minorWeight p (230177/150000 : ℝ) (115777/150000 : ℝ) (230177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (230177/150000:ℚ))
    (RatInterval.point_contains (115777/150000:ℚ)) (RatInterval.point_contains (230177/150000:ℚ))
  have h0 : (((366473443/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight39Corner2.range
    (RatInterval.point (230177/150000:ℚ)) (RatInterval.point (115777/150000:ℚ))
    (RatInterval.point (230177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight39Corner3 : MinorBoxPowers := ⟨⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(37779216628775,37843982329701),(37779216628775,37843982329701)⟩,⟨(25740870594972,25829202469981),(25740870594972,25829202469981)⟩,⟨(587578634179661,588170403340164),(589269696415939,589863587616906)⟩⟩
private theorem minor310Cell1Weight39Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (366473443/10000000000 : ℝ)≤minorWeight p (230177/150000 : ℝ) (230177/150000 : ℝ) (230177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (230177/150000:ℚ))
    (RatInterval.point_contains (230177/150000:ℚ)) (RatInterval.point_contains (230177/150000:ℚ))
  have h0 : (((366473443/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight39Corner3.range
    (RatInterval.point (230177/150000:ℚ)) (RatInterval.point (230177/150000:ℚ))
    (RatInterval.point (230177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight39 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(115777/150000:ℚ), (230177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(115777/150000:ℚ), (230177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(115777/150000:ℚ), (230177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (366473443/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(115777/150000:ℚ), (230177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight39Corner0Sound p hp) (minor310Cell1Weight39Corner1Sound p hp) (minor310Cell1Weight39Corner2Sound p hp) (minor310Cell1Weight39Corner3Sound p hp)


private def minor310Cell1Weight40Corner0 : MinorBoxPowers := ⟨⟨(3139298887605,3143983391491),(3139298887605,3143983391491)⟩,⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(5634235767954,5645917514487),(5634235767954,5645917514487)⟩,⟨(44439020055107,44455402749648),(44487728820704,44504141519954)⟩⟩
private theorem minor310Cell1Weight40Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1037594589/10000000000 : ℝ)≤minorWeight p (34441/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34441/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1037594589/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight40Corner0.range
    (RatInterval.point (34441/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight40Corner1 : MinorBoxPowers := ⟨⟨(3139298887605,3143983391491),(3139298887605,3143983391491)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(7613013218217,7620512458047),(7613013218217,7620512458047)⟩,⟨(73261733911686,73297796940670),(73335633636710,73371751323081)⟩⟩
private theorem minor310Cell1Weight40Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1037594589/10000000000 : ℝ)≤minorWeight p (34441/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34441/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1037594589/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight40Corner1.range
    (RatInterval.point (34441/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight40Corner2 : MinorBoxPowers := ⟨⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(8561062172445,8565865157086),(8561062172445,8565865157086)⟩,⟨(67968145175128,68000342121069),(68009631497075,68041858355441)⟩⟩
private theorem minor310Cell1Weight40Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1037594589/10000000000 : ℝ)≤minorWeight p (50241/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (50241/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1037594589/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight40Corner2.range
    (RatInterval.point (50241/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight40Corner3 : MinorBoxPowers := ⟨⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(11561678323500,11567758639338),(11561678323500,11567758639338)⟩,⟨(101426697486906,101484782490838),(101491762737308,101549901096080)⟩⟩
private theorem minor310Cell1Weight40Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1037594589/10000000000 : ℝ)≤minorWeight p (50241/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (50241/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1037594589/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight40Corner3.range
    (RatInterval.point (50241/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight40 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34441/50000:ℚ), (50241/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1037594589/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight40Corner0Sound p hp) (minor310Cell1Weight40Corner1Sound p hp) (minor310Cell1Weight40Corner2Sound p hp) (minor310Cell1Weight40Corner3Sound p hp)


private def minor310Cell1Weight41Corner0 : MinorBoxPowers := ⟨⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(7251497375772,7259915490248),(7251497375772,7259915490248)⟩,⟨(40136339618648,40150125688711),(40158667546530,40172466806922)⟩⟩
private theorem minor310Cell1Weight41Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (651210451/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (50241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50241/50000:ℚ))
  have h0 : (((651210451/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight41Corner1 : MinorBoxPowers := ⟨⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(9798266818654,9798987728009),(9798266818654,9798987728009)⟩,⟨(67968145175128,68000342121069),(68009631497075,68041858355441)⟩⟩
private theorem minor310Cell1Weight41Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (651210451/5000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (50241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50241/50000:ℚ))
  have h0 : (((651210451/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight41Corner2 : MinorBoxPowers := ⟨⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(6371564179114,6375261415459),(6371564179114,6375261415459)⟩,⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(9798266818654,9798987728009),(9798266818654,9798987728009)⟩,⟨(67968145175128,68000342121069),(68009631497075,68041858355441)⟩⟩
private theorem minor310Cell1Weight41Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (651210451/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (50241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50241/50000:ℚ))
  have h0 : (((651210451/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight41Corner3 : MinorBoxPowers := ⟨⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(14815187565985,14822693812802),(14815187565985,14822693812802)⟩,⟨(10150372778447,10150568009390),(10150372778447,10150568009390)⟩,⟨(13226071380945,13239476989996),(13226071380945,13239476989996)⟩,⟨(101426697486906,101484782490838),(101491762737308,101549901096080)⟩⟩
private theorem minor310Cell1Weight41Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (651210451/5000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (50241/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50241/50000:ℚ))
  have h0 : (((651210451/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50241/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight41 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34441/50000:ℚ), (50241/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (651210451/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34441/50000:ℚ), (50241/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight41Corner0Sound p hp) (minor310Cell1Weight41Corner1Sound p hp) (minor310Cell1Weight41Corner2Sound p hp) (minor310Cell1Weight41Corner3Sound p hp)


private theorem minor310Cell1Weight42First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (22309/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (22309/50000 : ℝ)
  have h2 : (⟨(22309/50000:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22309/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (408365789331/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(13703613866001/2500000000000:ℚ), (10986953442569/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) (right:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13703613866001/2500000000000:ℚ), (55751498791507/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3025757941613/500000000000:ℚ), (6177266066099/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(162819862567/2000000000000:ℚ), (408365789331/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) (right:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1670531789937/5000000000000:ℚ), (419391665643/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14290006376779/2500000000000:ℚ), (14607899270279/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14290006376779/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight42Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22309/50000 : ℝ)^p+(173/100 : ℝ)^p) (22309/50000 : ℝ) := by
  let v0 : ℝ := (22309/50000 : ℝ)
  have h0 : (⟨(22309/50000:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22309/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(162819862567/2000000000000:ℚ), (408365789331/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) (right:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(13703613866001/2500000000000:ℚ), (10986953442569/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) (right:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55628554776839/10000000000000:ℚ), (55751498791507/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6141392447363/1000000000000:ℚ), (6177266066099/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1670531789937/5000000000000:ℚ), (419391665643/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(29029395574243/5000000000000:ℚ), (14607899270279/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (29029395574243/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight42Data : MinorBoxPowers := ⟨⟨(814099312835,816731578662),(814099312835,816731578662)⟩,⟨(814099312835,816731578662),(814099312835,816731578662)⟩,⟨(54814455464004,54934767212845),(54814455464004,54934767212845)⟩,⟨(1672300731448,1683132472723),(1672300731448,1683132472723)⟩,⟨(182420350781632,182551297052363),(183101825911824,183233430205406)⟩⟩

private theorem minor310Cell1Weight42 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(46133353/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight42First p hp y hy)
  have boundY : minorWeight p (22309/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (22309/50000 : ℝ) (22309/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (22309/50000 : ℝ) y,minorWeight_swap p (22309/50000 : ℝ) (22309/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22309/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (22309/50000:ℚ)) (RatInterval.point_contains (22309/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell1Weight42Data.range (RatInterval.point (22309/50000:ℚ)) (RatInterval.point (22309/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((46133353/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight43First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (22309/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (22309/50000 : ℝ)
  have h2 : (⟨(22309/50000:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22309/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(13703613866001/2500000000000:ℚ), (31949816841777/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) (right:=powerIntervalFromScaled (227/100:ℚ) (127380884657943,127799267367108)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13703613866001/2500000000000:ℚ), (12779926736711/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3025757941613/500000000000:ℚ), (70800794121379/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(162819862567/2000000000000:ℚ), (408365789331/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) (right:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1670531789937/5000000000000:ℚ), (419391665643/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14290006376779/2500000000000:ℚ), (34565131165721/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14290006376779/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight43Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22309/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (22309/50000 : ℝ)
  have h0 : (⟨(22309/50000:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22309/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(162819862567/2000000000000:ℚ), (408365789331/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) (right:=powerIntervalFromScaled (22309/50000:ℚ) (814099312835,816731578662)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(162819862567/2000000000000:ℚ), (102091447333/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(898765641369/10000000000000:ℚ), (22623464729/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(13703613866001/2500000000000:ℚ), (10986953442569/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) (right:=powerIntervalFromScaled (173/100:ℚ) (54814455464004,54934767212845)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(14059907826517/625000000000:ℚ), (7052250740949/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-224773258068999/10000000000000:ℚ), (-28006698329389/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-28006698329389/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight43Data : MinorBoxPowers := ⟨⟨(814099312835,816731578662),(814099312835,816731578662)⟩,⟨(54814455464004,54934767212845),(54814455464004,54934767212845)⟩,⟨(0,2),(0,2)⟩,⟨(7506064156389,7513841805832),(7506064156389,7513841805832)⟩,⟨(178027352915301,178154072586389),(178688001813295,178815355412176)⟩⟩

private theorem minor310Cell1Weight43 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(422061087/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22309/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight43First p hp y hy)
  have boundY : minorWeight p (22309/50000 : ℝ) y (0 : ℝ)≤minorWeight p (22309/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (22309/50000 : ℝ) y,minorWeight_swap p (22309/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(22309/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (22309/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight43Data.range (RatInterval.point (22309/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((422061087/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight44Corner0 : MinorBoxPowers := ⟨⟨(3683541799379,3688279452683),(3683541799379,3688279452683)⟩,⟨(3683541799379,3688279452683),(3683541799379,3688279452683)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(4906230327950,4918858916106),(4906230327950,4918858916106)⟩,⟨(143044641196609,143138721202906),(143465297163163,143559758007288)⟩⟩
private theorem minor310Cell1Weight44Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (309639153/10000000000 : ℝ)≤minorWeight p (36259/50000 : ℝ) (36259/50000 : ℝ) (79059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36259/50000:ℚ))
    (RatInterval.point_contains (36259/50000:ℚ)) (RatInterval.point_contains (79059/50000:ℚ))
  have h0 : (((309639153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight44Corner0.range
    (RatInterval.point (36259/50000:ℚ)) (RatInterval.point (36259/50000:ℚ))
    (RatInterval.point (79059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight44Corner1 : MinorBoxPowers := ⟨⟨(3683541799379,3688279452683),(3683541799379,3688279452683)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(11630745479982,11637113242405),(11630745479982,11637113242405)⟩,⟨(374148623246848,374483668244461),(375286224932003,375622570439814)⟩⟩
private theorem minor310Cell1Weight44Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (309639153/10000000000 : ℝ)≤minorWeight p (36259/50000 : ℝ) (79059/50000 : ℝ) (79059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36259/50000:ℚ))
    (RatInterval.point_contains (79059/50000:ℚ)) (RatInterval.point_contains (79059/50000:ℚ))
  have h0 : (((309639153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight44Corner1.range
    (RatInterval.point (36259/50000:ℚ)) (RatInterval.point (79059/50000:ℚ))
    (RatInterval.point (79059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight44Corner2 : MinorBoxPowers := ⟨⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(3683541799379,3688279452683),(3683541799379,3688279452683)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(11630745479982,11637113242405),(11630745479982,11637113242405)⟩,⟨(374148623246848,374483668244461),(375286224932003,375622570439814)⟩⟩
private theorem minor310Cell1Weight44Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (309639153/10000000000 : ℝ)≤minorWeight p (79059/50000 : ℝ) (36259/50000 : ℝ) (79059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79059/50000:ℚ))
    (RatInterval.point_contains (36259/50000:ℚ)) (RatInterval.point_contains (79059/50000:ℚ))
  have h0 : (((309639153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight44Corner2.range
    (RatInterval.point (79059/50000:ℚ)) (RatInterval.point (36259/50000:ℚ))
    (RatInterval.point (79059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight44Corner3 : MinorBoxPowers := ⟨⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(41460830169874,41536884507471),(41460830169874,41536884507471)⟩,⟨(27501142587614,27602129448552),(27501142587614,27602129448552)⟩,⟨(686792335788030,687510533468370),(688907434110438,689628367642284)⟩⟩
private theorem minor310Cell1Weight44Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (309639153/10000000000 : ℝ)≤minorWeight p (79059/50000 : ℝ) (79059/50000 : ℝ) (79059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79059/50000:ℚ))
    (RatInterval.point_contains (79059/50000:ℚ)) (RatInterval.point_contains (79059/50000:ℚ))
  have h0 : (((309639153/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight44Corner3.range
    (RatInterval.point (79059/50000:ℚ)) (RatInterval.point (79059/50000:ℚ))
    (RatInterval.point (79059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight44 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36259/50000:ℚ), (79059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36259/50000:ℚ), (79059/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36259/50000:ℚ), (79059/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (309639153/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36259/50000:ℚ), (79059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight44Corner0Sound p hp) (minor310Cell1Weight44Corner1Sound p hp) (minor310Cell1Weight44Corner2Sound p hp) (minor310Cell1Weight44Corner3Sound p hp)


private def minor310Cell1Weight45Corner0 : MinorBoxPowers := ⟨⟨(2909187096961,2913813688942),(2909187096961,2913813688942)⟩,⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(5378127686381,5390183618201),(5378127686381,5390183618201)⟩,⟨(44589197162849,44605672409158),(44641939691407,44658447471797)⟩⟩
private theorem minor310Cell1Weight45Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (974013183/10000000000 : ℝ)≤minorWeight p (100823/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100823/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((974013183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight45Corner0.range
    (RatInterval.point (100823/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight45Corner1 : MinorBoxPowers := ⟨⟨(2909187096961,2913813688942),(2909187096961,2913813688942)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(7517754622592,7525502105143),(7517754622592,7525502105143)⟩,⟨(77060530034096,77099426184370),(77144335112217,77183294294574)⟩⟩
private theorem minor310Cell1Weight45Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (974013183/10000000000 : ℝ)≤minorWeight p (100823/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100823/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((974013183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight45Corner1.range
    (RatInterval.point (100823/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight45Corner2 : MinorBoxPowers := ⟨⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(8551179122542,8556012240886),(8551179122542,8556012240886)⟩,⟨(70944698701476,70979057462289),(70994550520482,71028945754384)⟩⟩
private theorem minor310Cell1Weight45Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (974013183/10000000000 : ℝ)≤minorWeight p (153223/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (153223/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((974013183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight45Corner2.range
    (RatInterval.point (153223/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight45Corner3 : MinorBoxPowers := ⟨⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(11945472119537,11953168486480),(11945472119537,11953168486480)⟩,⟨(109086845605976,109151281286714),(109166893796062,109231396560318)⟩⟩
private theorem minor310Cell1Weight45Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (974013183/10000000000 : ℝ)≤minorWeight p (153223/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (153223/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((974013183/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight45Corner3.range
    (RatInterval.point (153223/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight45 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100823/150000:ℚ), (153223/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (974013183/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight45Corner0Sound p hp) (minor310Cell1Weight45Corner1Sound p hp) (minor310Cell1Weight45Corner2Sound p hp) (minor310Cell1Weight45Corner3Sound p hp)


private def minor310Cell1Weight46Corner0 : MinorBoxPowers := ⟨⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(6975772995027,6984848454764),(6975772995027,6984848454764)⟩,⟨(39717872953793,39731412382773),(39743525334347,39757079851396)⟩⟩
private theorem minor310Cell1Weight46Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (623222823/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (153223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (153223/150000:ℚ))
  have h0 : (((623222823/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (153223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight46Corner1 : MinorBoxPowers := ⟨⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(9751004947747,9751892602126),(9751004947747,9751892602126)⟩,⟨(70944698701476,70979057462289),(70994550520482,71028945754384)⟩⟩
private theorem minor310Cell1Weight46Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (623222823/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (153223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (153223/150000:ℚ))
  have h0 : (((623222823/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (153223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight46Corner2 : MinorBoxPowers := ⟨⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(6034398977516,6038323069107),(6034398977516,6038323069107)⟩,⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(9751004947747,9751892602126),(9751004947747,9751892602126)⟩,⟨(70944698701476,70979057462289),(70994550520482,71028945754384)⟩⟩
private theorem minor310Cell1Weight46Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (623222823/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (153223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (153223/150000:ℚ))
  have h0 : (((623222823/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (153223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight46Corner3 : MinorBoxPowers := ⟨⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(15431427275451,15440056592328),(15431427275451,15440056592328)⟩,⟨(10682141036718,10683049445414),(10682141036718,10683049445414)⟩,⟨(13615099875004,13630331370987),(13615099875004,13630331370987)⟩,⟨(109086845605976,109151281286714),(109166893796062,109231396560318)⟩⟩
private theorem minor310Cell1Weight46Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (623222823/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (153223/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (153223/150000:ℚ))
  have h0 : (((623222823/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (153223/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight46 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100823/150000:ℚ), (153223/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (623222823/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100823/150000:ℚ), (153223/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight46Corner0Sound p hp) (minor310Cell1Weight46Corner1Sound p hp) (minor310Cell1Weight46Corner2Sound p hp) (minor310Cell1Weight46Corner3Sound p hp)


private theorem minor310Cell1Weight47First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (71677/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (71677/150000 : ℝ)
  have h2 : (⟨(71677/150000:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71677/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1010442705029/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(51917461791641/10000000000000:ℚ), (26013887153953/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) (right:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51917461791641/10000000000000:ℚ), (10607643402587/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57316877817971/10000000000000:ℚ), (14691586112583/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40298496043/400000000000:ℚ), (1010442705029/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) (right:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4134625694011/10000000000000:ℚ), (207544931613/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53165979185711/10000000000000:ℚ), (54631718756321/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53165979185711/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight47Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((71677/150000 : ℝ)^p+(17/10 : ℝ)^p) (71677/150000 : ℝ) := by
  let v0 : ℝ := (71677/150000 : ℝ)
  have h0 : (⟨(71677/150000:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71677/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(40298496043/400000000000:ℚ), (1010442705029/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) (right:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(51917461791641/10000000000000:ℚ), (26013887153953/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) (right:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13231231048179/2500000000000:ℚ), (10607643402587/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(29214558154379/5000000000000:ℚ), (14691586112583/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4134625694011/10000000000000:ℚ), (207544931613/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(27139108838249/5000000000000:ℚ), (54631718756321/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (27139108838249/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight47Data : MinorBoxPowers := ⟨⟨(1007462401075,1010442705029),(1007462401075,1010442705029)⟩,⟨(1007462401075,1010442705029),(1007462401075,1010442705029)⟩,⟨(51917461791641,52027774307906),(51917461791641,52027774307906)⟩,⟨(1946719821111,1958254541056),(1946719821111,1958254541056)⟩,⟨(169014115382497,169132247918684),(169625928918146,169744640652491)⟩⟩

private theorem minor310Cell1Weight47 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(115863373/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight47First p hp y hy)
  have boundY : minorWeight p (71677/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (71677/150000 : ℝ) (71677/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (71677/150000 : ℝ) y,minorWeight_swap p (71677/150000 : ℝ) (71677/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(71677/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (71677/150000:ℚ)) (RatInterval.point_contains (71677/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell1Weight47Data.range (RatInterval.point (71677/150000:ℚ)) (RatInterval.point (71677/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((115863373/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell1Weight48First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (71677/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (71677/150000 : ℝ)
  have h2 : (⟨(71677/150000:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71677/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(51917461791641/10000000000000:ℚ), (26624417201441/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) (right:=powerIntervalFromScaled (23/10:ℚ) (132679309602179,133122086007205)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51917461791641/10000000000000:ℚ), (133122086007207/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57316877817971/10000000000000:ℚ), (73749635647993/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(40298496043/400000000000:ℚ), (1010442705029/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) (right:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4134625694011/10000000000000:ℚ), (207544931613/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(53165979185711/10000000000000:ℚ), (5734585824079/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (53165979185711/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight48Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((71677/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (71677/150000 : ℝ)
  have h0 : (⟨(71677/150000:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71677/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(40298496043/400000000000:ℚ), (1010442705029/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) (right:=powerIntervalFromScaled (71677/150000:ℚ) (1007462401075,1010442705029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(40298496043/400000000000:ℚ), (1010442705031/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(556119245393/5000000000000:ℚ), (44782820687/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(51917461791641/10000000000000:ℚ), (26013887153953/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) (right:=powerIntervalFromScaled (17/10:ℚ) (51917461791641,52027774307906)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(106534631596447/5000000000000:ℚ), (106865048428439/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-53154464591523/2500000000000:ℚ), (-211949692675719/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-211949692675719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight48Data : MinorBoxPowers := ⟨⟨(1007462401075,1010442705029),(1007462401075,1010442705029)⟩,⟨(51917461791641,52027774307906),(51917461791641,52027774307906)⟩,⟨(0,2),(0,2)⟩,⟨(7943083541780,7949689758117),(7943083541780,7949689758117)⟩,⟨(163750458183581,163863630506188),(164339015581919,164452740478465)⟩⟩

private theorem minor310Cell1Weight48 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(485475879/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (71677/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight48First p hp y hy)
  have boundY : minorWeight p (71677/150000 : ℝ) y (0 : ℝ)≤minorWeight p (71677/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (71677/150000 : ℝ) y,minorWeight_swap p (71677/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(71677/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (71677/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight48Data.range (RatInterval.point (71677/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((485475879/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight49Corner0 : MinorBoxPowers := ⟨⟨(2995597535860,3000248526495),(2995597535860,3000248526495)⟩,⟨(2995597535860,3000248526495),(2995597535860,3000248526495)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(4233829689683,4246986856889),(4233829689683,4246986856889)⟩,⟨(155756562930882,155862282709952),(156254588255767,156360769421880)⟩⟩
private theorem minor310Cell1Weight49Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (65007399/2500000000 : ℝ)≤minorWeight p (101777/150000 : ℝ) (101777/150000 : ℝ) (244177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (101777/150000:ℚ))
    (RatInterval.point_contains (101777/150000:ℚ)) (RatInterval.point_contains (244177/150000:ℚ))
  have h0 : (((65007399/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight49Corner0.range
    (RatInterval.point (101777/150000:ℚ)) (RatInterval.point (101777/150000:ℚ))
    (RatInterval.point (244177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight49Corner1 : MinorBoxPowers := ⟨⟨(2995597535860,3000248526495),(2995597535860,3000248526495)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(11159937348313,11164375731083),(11159937348313,11164375731083)⟩,⟨(427390301425896,427787088163779),(428781082869831,429179505369672)⟩⟩
private theorem minor310Cell1Weight49Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (65007399/2500000000 : ℝ)≤minorWeight p (101777/150000 : ℝ) (244177/150000 : ℝ) (244177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (101777/150000:ℚ))
    (RatInterval.point_contains (244177/150000:ℚ)) (RatInterval.point_contains (244177/150000:ℚ))
  have h0 : (((65007399/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight49Corner1.range
    (RatInterval.point (101777/150000:ℚ)) (RatInterval.point (244177/150000:ℚ))
    (RatInterval.point (244177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight49Corner2 : MinorBoxPowers := ⟨⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(2995597535860,3000248526495),(2995597535860,3000248526495)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(11159937348313,11164375731083),(11159937348313,11164375731083)⟩,⟨(427390301425896,427787088163779),(428781082869831,429179505369672)⟩⟩
private theorem minor310Cell1Weight49Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (65007399/2500000000 : ℝ)≤minorWeight p (244177/150000 : ℝ) (101777/150000 : ℝ) (244177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (244177/150000:ℚ))
    (RatInterval.point_contains (101777/150000:ℚ)) (RatInterval.point_contains (244177/150000:ℚ))
  have h0 : (((65007399/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight49Corner2.range
    (RatInterval.point (244177/150000:ℚ)) (RatInterval.point (101777/150000:ℚ))
    (RatInterval.point (244177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight49Corner3 : MinorBoxPowers := ⟨⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(45378306808988,45466836841157),(45378306808988,45466836841157)⟩,⟨(29325308934341,29439843971159),(29325308934341,29439843971159)⟩,⟨(799123394064737,799989006127416),(801740928750886,802610024738013)⟩⟩
private theorem minor310Cell1Weight49Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (65007399/2500000000 : ℝ)≤minorWeight p (244177/150000 : ℝ) (244177/150000 : ℝ) (244177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (244177/150000:ℚ))
    (RatInterval.point_contains (244177/150000:ℚ)) (RatInterval.point_contains (244177/150000:ℚ))
  have h0 : (((65007399/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight49Corner3.range
    (RatInterval.point (244177/150000:ℚ)) (RatInterval.point (244177/150000:ℚ))
    (RatInterval.point (244177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight49 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(101777/150000:ℚ), (244177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(101777/150000:ℚ), (244177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(101777/150000:ℚ), (244177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (65007399/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(101777/150000:ℚ), (244177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight49Corner0Sound p hp) (minor310Cell1Weight49Corner1Sound p hp) (minor310Cell1Weight49Corner2Sound p hp) (minor310Cell1Weight49Corner3Sound p hp)


private def minor310Cell1Weight50Corner0 : MinorBoxPowers := ⟨⟨(2690794202799,2695344167064),(2690794202799,2695344167064)⟩,⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(5128393889131,5140772354013),(5128393889131,5140772354013)⟩,⟨(44866205978428,44882852268680),(44923102467142,44939783941566)⟩⟩
private theorem minor310Cell1Weight50Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (456428879/5000000000 : ℝ)≤minorWeight p (98323/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98323/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((456428879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight50Corner0.range
    (RatInterval.point (98323/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight50Corner1 : MinorBoxPowers := ⟨⟨(2690794202799,2695344167064),(2690794202799,2695344167064)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(7417232361637,7425237089566),(7417232361637,7425237089566)⟩,⟨(81116291426429,81158263423748),(81210837552253,81252881860524)⟩⟩
private theorem minor310Cell1Weight50Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (456428879/5000000000 : ℝ)≤minorWeight p (98323/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98323/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((456428879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight50Corner1.range
    (RatInterval.point (98323/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight50Corner2 : MinorBoxPowers := ⟨⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(8535841847795,8540721648510),(8535841847795,8540721648510)⟩,⟨(74153539161614,74190263009385),(74212423340895,74249190914955)⟩⟩
private theorem minor310Cell1Weight50Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (456428879/5000000000 : ℝ)≤minorWeight p (155723/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (155723/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((456428879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight50Corner2.range
    (RatInterval.point (155723/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight50Corner3 : MinorBoxPowers := ⟨⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(12336061352077,12345448449558),(12336061352077,12345448449558)⟩,⟨(117210393562395,117281709377322),(117307083630960,117378482194714)⟩⟩
private theorem minor310Cell1Weight50Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (456428879/5000000000 : ℝ)≤minorWeight p (155723/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (155723/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((456428879/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight50Corner3.range
    (RatInterval.point (155723/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight50 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98323/150000:ℚ), (155723/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (456428879/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight50Corner0Sound p hp) (minor310Cell1Weight50Corner1Sound p hp) (minor310Cell1Weight50Corner2Sound p hp) (minor310Cell1Weight50Corner3Sound p hp)


private def minor310Cell1Weight51Corner0 : MinorBoxPowers := ⟨⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(6705902421669,6715583259993),(6705902421669,6715583259993)⟩,⟨(39427249999135,39440618777940),(39456230715596,39469616487804)⟩⟩
private theorem minor310Cell1Weight51Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (74600059/625000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (155723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155723/150000:ℚ))
  have h0 : (((74600059/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight51Corner1 : MinorBoxPowers := ⟨⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(9698794112013,9699865013716),(9698794112013,9699865013716)⟩,⟨(74153539161614,74190263009385),(74212423340895,74249190914955)⟩⟩
private theorem minor310Cell1Weight51Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (74600059/625000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (155723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155723/150000:ℚ))
  have h0 : (((74600059/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight51Corner2 : MinorBoxPowers := ⟨⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(5709545862281,5713665610290),(5709545862281,5713665610290)⟩,⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(9698794112013,9699865013716),(9698794112013,9699865013716)⟩,⟨(74153539161614,74190263009385),(74212423340895,74249190914955)⟩⟩
private theorem minor310Cell1Weight51Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (74600059/625000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (155723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155723/150000:ℚ))
  have h0 : (((74600059/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight51Corner3 : MinorBoxPowers := ⟨⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(16064812916597,16074629657507),(16064812916597,16074629657507)⟩,⟨(11232481307038,11234163766409),(11232481307038,11234163766409)⟩,⟨(14010306721206,14027434536368),(14010306721206,14027434536368)⟩,⟨(117210393562395,117281709377322),(117307083630960,117378482194714)⟩⟩
private theorem minor310Cell1Weight51Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (74600059/625000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (155723/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155723/150000:ℚ))
  have h0 : (((74600059/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155723/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight51 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98323/150000:ℚ), (155723/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (74600059/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98323/150000:ℚ), (155723/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight51Corner0Sound p hp) (minor310Cell1Weight51Corner1Sound p hp) (minor310Cell1Weight51Corner2Sound p hp) (minor310Cell1Weight51Corner3Sound p hp)


private theorem minor310Cell1Weight52First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (76427/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (76427/150000 : ℝ)
  have h2 : (⟨(76427/150000:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76427/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (246627121183/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49126059109041/10000000000000:ℚ), (4922693455143/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) (right:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49126059109041/10000000000000:ℚ), (10092014031469/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54235169256381/10000000000000:ℚ), (55909757734339/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1229814077641/10000000000000:ℚ), (246627121183/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) (right:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2523578487319/5000000000000:ℚ), (5065721069099/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24584724093641/5000000000000:ℚ), (50862600759701/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24584724093641/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight52Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((76427/150000 : ℝ)^p+(167/100 : ℝ)^p) (76427/150000 : ℝ) := by
  let v0 : ℝ := (76427/150000 : ℝ)
  have h0 : (⟨(76427/150000:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76427/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1229814077641/10000000000000:ℚ), (246627121183/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) (right:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49126059109041/10000000000000:ℚ), (4922693455143/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) (right:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25177936593341/5000000000000:ℚ), (10092014031469/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3474555249881/625000000000:ℚ), (55909757734339/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2523578487319/5000000000000:ℚ), (5065721069099/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(50527162928997/10000000000000:ℚ), (50862600759701/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (50527162928997/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight52Data : MinorBoxPowers := ⟨⟨(1229814077641,1233135605915),(1229814077641,1233135605915)⟩,⟨(1229814077641,1233135605915),(1229814077641,1233135605915)⟩,⟨(49126059109041,49226934551430),(49126059109041,49226934551430)⟩,⟨(2244174929637,2256313604507),(2244174929637,2256313604507)⟩,⟨(156857938176074,156964678831243),(157406867388874,157514117567306)⟩⟩

private theorem minor310Cell1Weight52 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(143844401/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight52First p hp y hy)
  have boundY : minorWeight p (76427/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (76427/150000 : ℝ) (76427/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (76427/150000 : ℝ) y,minorWeight_swap p (76427/150000 : ℝ) (76427/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(76427/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (76427/150000:ℚ)) (RatInterval.point_contains (76427/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell1Weight52Data.range (RatInterval.point (76427/150000:ℚ)) (RatInterval.point (76427/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((143844401/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight53First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (76427/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (76427/150000 : ℝ)
  have h2 : (⟨(76427/150000:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76427/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49126059109041/10000000000000:ℚ), (69296644704783/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) (right:=powerIntervalFromScaled (233/100:ℚ) (138125155153540,138593289409566)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49126059109041/10000000000000:ℚ), (4331040294049/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54235169256381/10000000000000:ℚ), (76780682332901/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1229814077641/10000000000000:ℚ), (246627121183/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) (right:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2523578487319/5000000000000:ℚ), (5065721069099/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24584724093641/5000000000000:ℚ), (37128551922791/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24584724093641/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight53Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((76427/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (76427/150000 : ℝ)
  have h0 : (⟨(76427/150000:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76427/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1229814077641/10000000000000:ℚ), (246627121183/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) (right:=powerIntervalFromScaled (76427/150000:ℚ) (1229814077641,1233135605915)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1229814077641/10000000000000:ℚ), (1233135605917/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(271542948343/2000000000000:ℚ), (1366314251357/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49126059109041/10000000000000:ℚ), (4922693455143/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) (right:=powerIntervalFromScaled (167/100:ℚ) (49126059109041,49226934551430)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(12600834161469/625000000000:ℚ), (8088969885491/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-5021663309889/250000000000:ℚ), (-200247032332147/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-200247032332147/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight53Data : MinorBoxPowers := ⟨⟨(1229814077641,1233135605915),(1229814077641,1233135605915)⟩,⟨(49126059109041,49226934551430),(49126059109041,49226934551430)⟩,⟨(0,2),(0,2)⟩,⟨(8361769723296,8367172356060),(8361769723296,8367172356060)⟩,⟨(150634454139859,150735451716343),(151157792941551,151259271045719)⟩⟩

private theorem minor310Cell1Weight53 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(69432757/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (76427/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight53First p hp y hy)
  have boundY : minorWeight p (76427/150000 : ℝ) y (0 : ℝ)≤minorWeight p (76427/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (76427/150000 : ℝ) y,minorWeight_swap p (76427/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(76427/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (76427/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight53Data.range (RatInterval.point (76427/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((69432757/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight54Corner0 : MinorBoxPowers := ⟨⟨(2400496955727,2404909360553),(2400496955727,2404909360553)⟩,⟨(2400496955727,2404909360553),(2400496955727,2404909360553)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(3615393095601,3628696373728),(3615393095601,3628696373728)⟩,⟨(171164624291357,171284795102499),(171752108684471,171872837485323)⟩⟩
private theorem minor310Cell1Weight54Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (21035279/1000000000 : ℝ)≤minorWeight p (94777/150000 : ℝ) (94777/150000 : ℝ) (251177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (94777/150000:ℚ))
    (RatInterval.point_contains (94777/150000:ℚ)) (RatInterval.point_contains (251177/150000:ℚ))
  have h0 : (((21035279/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight54Corner0.range
    (RatInterval.point (94777/150000:ℚ)) (RatInterval.point (94777/150000:ℚ))
    (RatInterval.point (251177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight54Corner1 : MinorBoxPowers := ⟨⟨(2400496955727,2404909360553),(2400496955727,2404909360553)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(10642614732048,10645016574843),(10642614732048,10645016574843)⟩,⟨(488128928241273,488598148595563),(489816318398385,490287578888235)⟩⟩
private theorem minor310Cell1Weight54Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (21035279/1000000000 : ℝ)≤minorWeight p (94777/150000 : ℝ) (251177/150000 : ℝ) (251177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (94777/150000:ℚ))
    (RatInterval.point_contains (251177/150000:ℚ)) (RatInterval.point_contains (251177/150000:ℚ))
  have h0 : (((21035279/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight54Corner1.range
    (RatInterval.point (94777/150000:ℚ)) (RatInterval.point (251177/150000:ℚ))
    (RatInterval.point (251177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight54Corner2 : MinorBoxPowers := ⟨⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(2400496955727,2404909360553),(2400496955727,2404909360553)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(10642614732048,10645016574843),(10642614732048,10645016574843)⟩,⟨(488128928241273,488598148595563),(489816318398385,490287578888235)⟩⟩
private theorem minor310Cell1Weight54Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (21035279/1000000000 : ℝ)≤minorWeight p (251177/150000 : ℝ) (94777/150000 : ℝ) (251177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (251177/150000:ℚ))
    (RatInterval.point_contains (94777/150000:ℚ)) (RatInterval.point_contains (251177/150000:ℚ))
  have h0 : (((21035279/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight54Corner2.range
    (RatInterval.point (251177/150000:ℚ)) (RatInterval.point (94777/150000:ℚ))
    (RatInterval.point (251177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight54Corner3 : MinorBoxPowers := ⟨⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(49539343312246,49641603310159),(49539343312246,49641603310159)⟩,⟨(31213757412973,31342754406559),(31213757412973,31342754406559)⟩,⟨(925854295254313,926890898865790),(929063157707716,930104149257581)⟩⟩
private theorem minor310Cell1Weight54Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (21035279/1000000000 : ℝ)≤minorWeight p (251177/150000 : ℝ) (251177/150000 : ℝ) (251177/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (251177/150000:ℚ))
    (RatInterval.point_contains (251177/150000:ℚ)) (RatInterval.point_contains (251177/150000:ℚ))
  have h0 : (((21035279/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight54Corner3.range
    (RatInterval.point (251177/150000:ℚ)) (RatInterval.point (251177/150000:ℚ))
    (RatInterval.point (251177/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight54 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(94777/150000:ℚ), (251177/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(94777/150000:ℚ), (251177/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(94777/150000:ℚ), (251177/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (21035279/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(94777/150000:ℚ), (251177/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight54Corner0Sound p hp) (minor310Cell1Weight54Corner1Sound p hp) (minor310Cell1Weight54Corner2Sound p hp) (minor310Cell1Weight54Corner3Sound p hp)


private def minor310Cell1Weight55Corner0 : MinorBoxPowers := ⟨⟨(2483798679366,2488254956369),(2483798679366,2488254956369)⟩,⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(4885006336275,4897656946422),(4885006336275,4897656946422)⟩,⟨(45270022604279,45286918995085),(45331221869628,45348156241622)⟩⟩
private theorem minor310Cell1Weight55Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (53389263/625000000 : ℝ)≤minorWeight p (31941/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31941/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((53389263/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight55Corner0.range
    (RatInterval.point (31941/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight55Corner1 : MinorBoxPowers := ⟨⟨(2483798679366,2488254956369),(2483798679366,2488254956369)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(7311469068410,7319739156537),(7311469068410,7319739156537)⟩,⟨(85439942981991,85485249184096),(85546131084202,85591519866065)⟩⟩
private theorem minor310Cell1Weight55Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (53389263/625000000 : ℝ)≤minorWeight p (31941/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31941/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((53389263/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight55Corner1.range
    (RatInterval.point (31941/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight55Corner2 : MinorBoxPowers := ⟨⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(8515053216760,8519996133884),(8515053216760,8519996133884)⟩,⟨(77605109218827,77644415363499),(77673752951449,77713110842766)⟩⟩
private theorem minor310Cell1Weight55Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (53389263/625000000 : ℝ)≤minorWeight p (52741/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52741/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((53389263/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight55Corner2.range
    (RatInterval.point (52741/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight55Corner3 : MinorBoxPowers := ⟨⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(12733466226189,12744619745506),(12733466226189,12744619745506)⟩,⟨(125818530048029,125897288293715),(125933641853958,126012500633097)⟩⟩
private theorem minor310Cell1Weight55Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (53389263/625000000 : ℝ)≤minorWeight p (52741/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52741/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((53389263/625000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight55Corner3.range
    (RatInterval.point (52741/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight55 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31941/50000:ℚ), (52741/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (53389263/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight55Corner0Sound p hp) (minor310Cell1Weight55Corner1Sound p hp) (minor310Cell1Weight55Corner2Sound p hp) (minor310Cell1Weight55Corner3Sound p hp)


private def minor310Cell1Weight56Corner0 : MinorBoxPowers := ⟨⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(6441863185437,6452098458459),(6441863185437,6452098458459)⟩,⟨(39262921553638,39276194075011),(39295263014080,39308554466447)⟩⟩
private theorem minor310Cell1Weight56Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1143672931/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (52741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52741/50000:ℚ))
  have h0 : (((1143672931/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight56Corner1 : MinorBoxPowers := ⟨⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(9641642237697,9642912569187),(9641642237697,9642912569187)⟩,⟨(77605109218827,77644415363499),(77673752951449,77713110842766)⟩⟩
private theorem minor310Cell1Weight56Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1143672931/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (52741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52741/50000:ℚ))
  have h0 : (((1143672931/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight56Corner2 : MinorBoxPowers := ⟨⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(5396764327890,5401050000447),(5396764327890,5401050000447)⟩,⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(9641642237697,9642912569187),(9641642237697,9642912569187)⟩,⟨(77605109218827,77644415363499),(77673752951449,77713110842766)⟩⟩
private theorem minor310Cell1Weight56Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1143672931/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (52741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52741/50000:ℚ))
  have h0 : (((1143672931/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight56Corner3 : MinorBoxPowers := ⟨⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(16715591556930,16726661908136),(16715591556930,16726661908136)⟩,⟨(11801728407273,11804248115634),(11801728407273,11804248115634)⟩,⟨(14411708596148,14430804002469),(14411708596148,14430804002469)⟩,⟨(125818530048029,125897288293715),(125933641853958,126012500633097)⟩⟩
private theorem minor310Cell1Weight56Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (1143672931/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (52741/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52741/50000:ℚ))
  have h0 : (((1143672931/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52741/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight56 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31941/50000:ℚ), (52741/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1143672931/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31941/50000:ℚ), (52741/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight56Corner0Sound p hp) (minor310Cell1Weight56Corner1Sound p hp) (minor310Cell1Weight56Corner2Sound p hp) (minor310Cell1Weight56Corner3Sound p hp)


private theorem minor310Cell1Weight57First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27059/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27059/50000 : ℝ)
  have h2 : (⟨(27059/50000:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27059/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (148693764171/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(46438192164237/10000000000000:ℚ), (23265087168631/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) (right:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46438192164237/10000000000000:ℚ), (12004277994743/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51267764149317/10000000000000:ℚ), (53202960072701/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(74164509197/500000000000:ℚ), (148693764171/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) (right:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6087422914889/10000000000000:ℚ), (1221667966429/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11289856079293/2500000000000:ℚ), (11778884289453/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11289856079293/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight57Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27059/50000 : ℝ)^p+(41/25 : ℝ)^p) (27059/50000 : ℝ) := by
  let v0 : ℝ := (27059/50000 : ℝ)
  have h0 : (⟨(27059/50000:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27059/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(74164509197/500000000000:ℚ), (148693764171/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) (right:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(46438192164237/10000000000000:ℚ), (23265087168631/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) (right:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(47921482348177/10000000000000:ℚ), (12004277994743/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(52905316512387/10000000000000:ℚ), (53202960072701/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6087422914889/10000000000000:ℚ), (1221667966429/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(23398488340121/5000000000000:ℚ), (11778884289453/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (23398488340121/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell1Weight57Data : MinorBoxPowers := ⟨⟨(1483290183940,1486937641710),(1483290183940,1486937641710)⟩,⟨(1483290183940,1486937641710),(1483290183940,1486937641710)⟩,⟨(46438192164237,46530174337262),(46438192164237,46530174337262)⟩,⟨(2564987730954,2577618013941),(2564987730954,2577618013941)⟩,⟨(145891431256952,145988094510292),(146383646189299,146480757491302)⟩⟩

private theorem minor310Cell1Weight57 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(176680563/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight57First p hp y hy)
  have boundY : minorWeight p (27059/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27059/50000 : ℝ) (27059/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27059/50000 : ℝ) y,minorWeight_swap p (27059/50000 : ℝ) (27059/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27059/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell1Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27059/50000:ℚ)) (RatInterval.point_contains (27059/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell1Weight57Data.range (RatInterval.point (27059/50000:ℚ)) (RatInterval.point (27059/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((176680563/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell1Weight58First (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27059/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27059/50000 : ℝ)
  have h2 : (⟨(27059/50000:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27059/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(46438192164237/10000000000000:ℚ), (1126679871521/78125000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) (right:=powerIntervalFromScaled (59/25:ℚ) (143720545596817,144215023554688)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(46438192164237/10000000000000:ℚ), (14421502355469/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51267764149317/10000000000000:ℚ), (159790246098597/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(74164509197/500000000000:ℚ), (148693764171/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) (right:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6087422914889/10000000000000:ℚ), (1221667966429/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11289856079293/2500000000000:ℚ), (38425705795927/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11289856079293/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell1Weight58Second (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27059/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27059/50000 : ℝ)
  have h0 : (⟨(27059/50000:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27059/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(138/125:ℚ), (277/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(513/125:ℚ), (1027/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(74164509197/500000000000:ℚ), (148693764171/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) (right:=powerIntervalFromScaled (27059/50000:ℚ) (1483290183940,1486937641710)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(74164509197/500000000000:ℚ), (92933602607/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1637552363069/10000000000000:ℚ), (1647526907017/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(46438192164237/10000000000000:ℚ), (23265087168631/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) (right:=powerIntervalFromScaled (41/25:ℚ) (46438192164237,46530174337262)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(47645585160507/2500000000000:ℚ), (191145956177473/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-47377100953601/2500000000000:ℚ), (-188934813735011/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-188934813735011/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell1Weight58Data : MinorBoxPowers := ⟨⟨(1483290183940,1486937641710),(1483290183940,1486937641710)⟩,⟨(46438192164237,46530174337262),(46438192164237,46530174337262)⟩,⟨(0,2),(0,2)⟩,⟨(8761725234460,8765907576340),(8761725234460,8765907576340)⟩,⟨(138617319440895,138707409936232),(139081751891981,139172259269746)⟩⟩

private theorem minor310Cell1Weight58 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(316190921/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell1Weight58First p hp y hy)
  have boundY : minorWeight p (27059/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27059/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27059/50000 : ℝ) y,minorWeight_swap p (27059/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27059/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell1Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell1Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27059/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell1Weight58Data.range (RatInterval.point (27059/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((316190921/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell1Weight59Corner0 : MinorBoxPowers := ⟨⟨(1891192282940,1895250104061),(1891192282940,1895250104061)⟩,⟨(1891192282940,1895250104061),(1891192282940,1895250104061)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(3050095768123,3063198635728),(3050095768123,3063198635728)⟩,⟨(189477333146065,189615123621263),(190168510123531,190306974471324)⟩⟩
private theorem minor310Cell1Weight59Corner0Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (160272411/10000000000 : ℝ)≤minorWeight p (29259/50000 : ℝ) (29259/50000 : ℝ) (86059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29259/50000:ℚ))
    (RatInterval.point_contains (29259/50000:ℚ)) (RatInterval.point_contains (86059/50000:ℚ))
  have h0 : (((160272411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight59Corner0.range
    (RatInterval.point (29259/50000:ℚ)) (RatInterval.point (29259/50000:ℚ))
    (RatInterval.point (86059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight59Corner1 : MinorBoxPowers := ⟨⟨(1891192282940,1895250104061),(1891192282940,1895250104061)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(10079518938349,10079808197092),(10079518938349,10079808197092)⟩,⟨(557086525301766,557640241326785),(559119970102926,559676211191546)⟩⟩
private theorem minor310Cell1Weight59Corner1Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (160272411/10000000000 : ℝ)≤minorWeight p (29259/50000 : ℝ) (86059/50000 : ℝ) (86059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29259/50000:ℚ))
    (RatInterval.point_contains (86059/50000:ℚ)) (RatInterval.point_contains (86059/50000:ℚ))
  have h0 : (((160272411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight59Corner1.range
    (RatInterval.point (29259/50000:ℚ)) (RatInterval.point (86059/50000:ℚ))
    (RatInterval.point (86059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight59Corner2 : MinorBoxPowers := ⟨⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(1891192282940,1895250104061),(1891192282940,1895250104061)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(10079518938349,10079808197092),(10079518938349,10079808197092)⟩,⟨(557086525301766,557640241326785),(559119970102926,559676211191546)⟩⟩
private theorem minor310Cell1Weight59Corner2Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (160272411/10000000000 : ℝ)≤minorWeight p (86059/50000 : ℝ) (29259/50000 : ℝ) (86059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86059/50000:ℚ))
    (RatInterval.point_contains (29259/50000:ℚ)) (RatInterval.point_contains (86059/50000:ℚ))
  have h0 : (((160272411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight59Corner2.range
    (RatInterval.point (86059/50000:ℚ)) (RatInterval.point (29259/50000:ℚ))
    (RatInterval.point (86059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell1Weight59Corner3 : MinorBoxPowers := ⟨⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(53951659433311,54068971975377),(53951659433311,54068971975377)⟩,⟨(33166867092335,33311260043686),(33166867092335,33311260043686)⟩,⟨(1068351313649395,1069585297056504),(1072251836688498,1073491292107884)⟩⟩
private theorem minor310Cell1Weight59Corner3Sound (p : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p) :
    (160272411/10000000000 : ℝ)≤minorWeight p (86059/50000 : ℝ) (86059/50000 : ℝ) (86059/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell1Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86059/50000:ℚ))
    (RatInterval.point_contains (86059/50000:ℚ)) (RatInterval.point_contains (86059/50000:ℚ))
  have h0 : (((160272411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell1Weight59Corner3.range
    (RatInterval.point (86059/50000:ℚ)) (RatInterval.point (86059/50000:ℚ))
    (RatInterval.point (86059/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell1Weight59 (p x y z : ℝ) (hp : (⟨(388/125:ℚ), (777/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29259/50000:ℚ), (86059/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29259/50000:ℚ), (86059/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29259/50000:ℚ), (86059/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (160272411/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(388/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29259/50000:ℚ), (86059/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell1Weight59Corner0Sound p hp) (minor310Cell1Weight59Corner1Sound p hp) (minor310Cell1Weight59Corner2Sound p hp) (minor310Cell1Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((123323/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130723/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1601047981/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((123323/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130723/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (947715733/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((17027/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28927/150000 : ℚ) : ℝ))) (hy : (((17027/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28927/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1542171/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((17027/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28927/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((17027/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28927/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17027/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(100403559/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((164777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((181177/150000 : ℚ) : ℝ))) (hy : (((164777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((181177/150000 : ℚ) : ℝ))) (hz : (((164777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((181177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (112070139/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((120823/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((133223/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (306252421/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((120823/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((133223/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (225504829/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((12277/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((33677/150000 : ℚ) : ℝ))) (hy : (((12277/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((33677/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11664851/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((12277/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((33677/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((12277/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((33677/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(12277/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15798197/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((157777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((188177/150000 : ℚ) : ℝ))) (hy : (((157777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((188177/150000 : ℚ) : ℝ))) (hz : (((157777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((188177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (799940639/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((39441/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45241/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1458457523/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((39441/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45241/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (343671981/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((2509/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12809/50000 : ℚ) : ℝ))) (hy : (((2509/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((12809/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(844469/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((2509/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12809/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((2509/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12809/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2509/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(155684903/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((50259/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65059/50000 : ℚ) : ℝ))) (hy : (((50259/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65059/50000 : ℚ) : ℝ))) (hz : (((50259/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65059/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (358355913/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((115823/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((138223/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1385136433/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((115823/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((138223/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1637960367/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((2777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43177/150000 : ℚ) : ℝ))) (hy : (((2777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43177/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(945811/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((2777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43177/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((2777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2777/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(188639161/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((143777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((202177/150000 : ℚ) : ℝ))) (hy : (((143777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((202177/150000 : ℚ) : ℝ))) (hz : (((143777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((202177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (32231671/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((113323/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((140723/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (131258519/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((113323/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((140723/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1562443831/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47927/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((47927/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8057897/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47927/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47927/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(45123903/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((136777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209177/150000 : ℚ) : ℝ))) (hy : (((136777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209177/150000 : ℚ) : ℝ))) (hz : (((136777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (581899539/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((36941/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47741/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (310306419/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36941/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47741/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1491448913/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17559/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17559/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8597539/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17559/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17559/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8344531/312500000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((43259/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72059/50000 : ℚ) : ℝ))) (hy : (((43259/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72059/50000 : ℚ) : ℝ))) (hz : (((43259/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72059/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (503075541/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((108323/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145723/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1171417303/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((108323/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145723/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (28492911/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57427/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((57427/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7036727/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57427/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((57427/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(313275259/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((122777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((223177/150000 : ℚ) : ℝ))) (hy : (((122777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((223177/150000 : ℚ) : ℝ))) (hz : (((122777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((223177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (430926113/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((105823/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((148223/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (137932423/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((105823/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((148223/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1361731907/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62177/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((62177/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(72569163/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62177/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((62177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(364806319/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((115777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((230177/150000 : ℚ) : ℝ))) (hy : (((115777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((230177/150000 : ℚ) : ℝ))) (hz : (((115777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((230177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (366473443/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((34441/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50241/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1037594589/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((34441/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50241/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (651210451/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22309/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22309/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(46133353/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22309/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22309/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(422061087/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((36259/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79059/50000 : ℚ) : ℝ))) (hy : (((36259/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79059/50000 : ℚ) : ℝ))) (hz : (((36259/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79059/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (309639153/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((100823/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153223/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (974013183/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((100823/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153223/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (623222823/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71677/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((71677/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(115863373/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71677/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((71677/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(485475879/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((101777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((244177/150000 : ℚ) : ℝ))) (hy : (((101777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((244177/150000 : ℚ) : ℝ))) (hz : (((101777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((244177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (65007399/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((98323/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((155723/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (456428879/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((98323/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((155723/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (74600059/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76427/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((76427/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(143844401/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76427/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((76427/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(69432757/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((94777/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((251177/150000 : ℚ) : ℝ))) (hy : (((94777/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((251177/150000 : ℚ) : ℝ))) (hz : (((94777/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((251177/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (21035279/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((31941/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52741/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (53389263/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31941/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52741/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1143672931/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27059/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27059/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(176680563/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27059/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27059/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(316190921/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((388/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((777/250 : ℚ) : ℝ)))
    (hx : (((29259/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86059/50000 : ℚ) : ℝ))) (hy : (((29259/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86059/50000 : ℚ) : ℝ))) (hz : (((29259/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86059/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (160272411/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell1Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell1Weight59⟩

#print axioms solution
