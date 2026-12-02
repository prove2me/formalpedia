-- Prove2me | solution 1 for Hlawka310.movingContactCell19Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:29:39.817514+00:00
-- url     : https://prove2.me/submissions/82452453-4570-400b-9dbd-68c143cb2ba3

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

private def minor310Cell19Weight0Corner0 : MinorBoxPowers := ⟨⟨(5044512856638,5048856712560),(5044512856638,5048856712560)⟩,⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(7620441401157,7627464503379),(7620441401157,7627464503379)⟩,⟨(47024411926491,47041524410187),(47041945817709,47059068805296)⟩⟩
private theorem minor310Cell19Weight0Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1575365699/10000000000 : ℝ)≤minorWeight p (120959/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120959/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1575365699/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight0Corner0.range
    (RatInterval.point (120959/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight0Corner1 : MinorBoxPowers := ⟨⟨(5044512856638,5048856712560),(5044512856638,5048856712560)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(7895057652128,7901385550125),(7895057652128,7901385550125)⟩,⟨(50078593193340,50097558023209),(50096737828237,50115713796360)⟩⟩
private theorem minor310Cell19Weight0Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1575365699/10000000000 : ℝ)≤minorWeight p (120959/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120959/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1575365699/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight0Corner1.range
    (RatInterval.point (120959/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight0Corner2 : MinorBoxPowers := ⟨⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(8173538823152,8179128750345),(8173538823152,8179128750345)⟩,⟨(50386975667007,50406130010057),(50403234632088,50422398979255)⟩⟩
private theorem minor310Cell19Weight0Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1575365699/10000000000 : ℝ)≤minorWeight p (128359/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (128359/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1575365699/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight0Corner2.range
    (RatInterval.point (128359/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight0Corner3 : MinorBoxPowers := ⟨⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(8468086930095,8472861419670),(8468086930095,8472861419670)⟩,⟨(53526525060853,53547633583695),(53543349205582,53564468319431)⟩⟩
private theorem minor310Cell19Weight0Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1575365699/10000000000 : ℝ)≤minorWeight p (128359/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (128359/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((1575365699/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight0Corner3.range
    (RatInterval.point (128359/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight0 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120959/150000:ℚ), (128359/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1575365699/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight0Corner0Sound p hp) (minor310Cell19Weight0Corner1Sound p hp) (minor310Cell19Weight0Corner2Sound p hp) (minor310Cell19Weight0Corner3Sound p hp)


private def minor310Cell19Weight1Corner0 : MinorBoxPowers := ⟨⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(9649604284883,9650771080416),(9649604284883,9650771080416)⟩,⟨(47325018910085,47342311688363),(47340715862846,47358018068022)⟩⟩
private theorem minor310Cell19Weight1Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (96672141/500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (128359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128359/150000:ℚ))
  have h0 : (((96672141/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight1Corner1 : MinorBoxPowers := ⟨⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(9997345053766,9997354052396),(9997345053766,9997354052396)⟩,⟨(50386975667007,50406130010057),(50403234632088,50422398979255)⟩⟩
private theorem minor310Cell19Weight1Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (96672141/500000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (128359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128359/150000:ℚ))
  have h0 : (((96672141/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight1Corner2 : MinorBoxPowers := ⟨⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(9530752967330,9531329162143),(9530752967330,9531329162143)⟩,⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(9997345053766,9997354052396),(9997345053766,9997354052396)⟩,⟨(50386975667007,50406130010057),(50403234632088,50422398979255)⟩⟩
private theorem minor310Cell19Weight1Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (96672141/500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (128359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128359/150000:ℚ))
  have h0 : (((96672141/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight1Corner3 : MinorBoxPowers := ⟨⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(10484220594203,10484844994790),(10484220594203,10484844994790)⟩,⟨(6092920474564,6096718870126),(6092920474564,6096718870126)⟩,⟨(10356383672984,10357617283919),(10356383672984,10357617283919)⟩,⟨(53526525060853,53547633583695),(53543349205582,53564468319431)⟩⟩
private theorem minor310Cell19Weight1Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (96672141/500000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (128359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128359/150000:ℚ))
  have h0 : (((96672141/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight1 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120959/150000:ℚ), (128359/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (96672141/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120959/150000:ℚ), (128359/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight1Corner0Sound p hp) (minor310Cell19Weight1Corner1Sound p hp) (minor310Cell19Weight1Corner2Sound p hp) (minor310Cell19Weight1Corner3Sound p hp)


private theorem minor310Cell19Weight2First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (31291/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (31291/150000 : ℝ)
  have h2 : (⟨(31291/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31291/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3737132199/2500000000000:ℚ), (68894778927/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19391/150000:ℚ) (14948528796,15071359063)) (right:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(134599907151/15625000000:ℚ), (86377891611397/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) (right:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21539722276359/2500000000000:ℚ), (21611696597581/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12665356698499/1250000000000:ℚ), (102007207940583/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17116053381/2500000000000:ℚ), (68894778927/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) (right:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(71476638919/2500000000000:ℚ), (57596035183/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(101034873412077/10000000000000:ℚ), (101721301384907/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (101034873412077/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight2Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((31291/150000 : ℝ)^p+(197/100 : ℝ)^p) (31291/150000 : ℝ) := by
  let v0 : ℝ := (31291/150000 : ℝ)
  have h0 : (⟨(31291/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31291/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(17116053381/2500000000000:ℚ), (68894778927/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) (right:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(134599907151/15625000000:ℚ), (86377891611397/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) (right:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21553101197541/2500000000000:ℚ), (21611696597581/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6336611752077/625000000000:ℚ), (102007207940583/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(71476638919/2500000000000:ℚ), (57596035183/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(101097807857317/10000000000000:ℚ), (101721301384907/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (101097807857317/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight2Data : MinorBoxPowers := ⟨⟨(68464213524,68894778927),(68464213524,68894778927)⟩,⟨(68464213524,68894778927),(68464213524,68894778927)⟩,⟨(86143940576640,86377891611397),(86143940576640,86377891611397)⟩,⟨(247522403297,250645486037),(247522403297,250645486037)⟩,⟨(377698805226719,378021309301831),(379432576859246,379756970107566)⟩⟩

private theorem minor310Cell19Weight2 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6636121/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight2First p hp y hy)
  have boundY : minorWeight p (31291/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (31291/150000 : ℝ) (31291/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (31291/150000 : ℝ) y,minorWeight_swap p (31291/150000 : ℝ) (31291/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(31291/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (31291/150000:ℚ)) (RatInterval.point_contains (31291/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell19Weight2Data.range (RatInterval.point (31291/150000:ℚ)) (RatInterval.point (31291/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6636121/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight3First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(19391/150000 : ℝ)^p) (31291/150000 : ℝ) := by
  let v0 : ℝ := (19391/150000 : ℝ)
  have h0 : (⟨(19391/150000:ℚ), (19391/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19391/150000:ℚ)
  let v2 : ℝ := (31291/150000 : ℝ)
  have h2 : (⟨(31291/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31291/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(134599907151/15625000000:ℚ), (95024895475361/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) (right:=powerIntervalFromScaled (203/100:ℚ) (94756152105930,95024895475361)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3737132199/2500000000000:ℚ), (15071359063/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19391/150000:ℚ) (14948528796,15071359063)) (right:=powerIntervalFromScaled (19391/150000:ℚ) (14948528796,15071359063)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(21539722276359/2500000000000:ℚ), (11879995854303/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(12665356698499/1250000000000:ℚ), (112147160864621/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(17116053381/2500000000000:ℚ), (68894778927/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) (right:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(71476638919/2500000000000:ℚ), (57596035183/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(101034873412077/10000000000000:ℚ), (22372250861789/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (101034873412077/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight3Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((31291/150000 : ℝ)^p+(19391/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (31291/150000 : ℝ)
  have h0 : (⟨(31291/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31291/150000:ℚ)
  let v2 : ℝ := (19391/150000 : ℝ)
  have h2 : (⟨(19391/150000:ℚ), (19391/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19391/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(17116053381/2500000000000:ℚ), (68894778927/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) (right:=powerIntervalFromScaled (31291/150000:ℚ) (68464213524,68894778927)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3737132199/2500000000000:ℚ), (15071359063/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19391/150000:ℚ) (14948528796,15071359063)) (right:=powerIntervalFromScaled (19391/150000:ℚ) (14948528796,15071359063)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1042659279/125000000000:ℚ), (8396613799/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(12261673121/1250000000000:ℚ), (99080042829/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(134599907151/15625000000:ℚ), (86377891611397/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) (right:=powerIntervalFromScaled (197/100:ℚ) (86143940576640,86377891611397)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(22483568490503/625000000000:ℚ), (9026489673391/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-22560093346917/625000000000:ℚ), (-359638015805219/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-359638015805219/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight3Data : MinorBoxPowers := ⟨⟨(68464213524,68894778927),(68464213524,68894778927)⟩,⟨(86143940576640,86377891611397),(86143940576640,86377891611397)⟩,⟨(14948528796,15071359063),(14948528796,15071359063)⟩,⟨(3501687641593,3514165621432),(3501687641593,3514165621432)⟩,⟨(377304115789405,377626190059591),(379034878214828,379358837952889)⟩⟩

private theorem minor310Cell19Weight3 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(19391/150000 : ℝ)^p) : minorWeight p x y z≤(9313881/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19391/150000:ℚ), (31291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(19391/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight3First p hp y hy)
  have boundY : minorWeight p (31291/150000 : ℝ) y (19391/150000 : ℝ)≤minorWeight p (31291/150000 : ℝ) (197/100 : ℝ) (19391/150000 : ℝ) := by
    rw [minorWeight_swap p (31291/150000 : ℝ) y,minorWeight_swap p (31291/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(31291/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (31291/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (19391/150000:ℚ))
  have exactUpper : ((minor310Cell19Weight3Data.range (RatInterval.point (31291/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (19391/150000:ℚ))).hi:ℝ)≤
      (((9313881/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight4Corner0 : MinorBoxPowers := ⟨⟨(14100865080462,14106969395293),(14100865080462,14106969395293)⟩,⟨(14100865080462,14106969395293),(14100865080462,14106969395293)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(12898065135078,12909234789125),(12898065135078,12909234789125)⟩,⟨(136596346864646,136680306165920),(136730713629824,136814787134678)⟩⟩
private theorem minor310Cell19Weight4Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (855399481/10000000000 : ℝ)≤minorWeight p (167141/150000 : ℝ) (167141/150000 : ℝ) (183541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167141/150000:ℚ))
    (RatInterval.point_contains (167141/150000:ℚ)) (RatInterval.point_contains (183541/150000:ℚ))
  have h0 : (((855399481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight4Corner0.range
    (RatInterval.point (167141/150000:ℚ)) (RatInterval.point (167141/150000:ℚ))
    (RatInterval.point (183541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight4Corner1 : MinorBoxPowers := ⟨⟨(14100865080462,14106969395293),(14100865080462,14106969395293)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(14398892199772,14416758203597),(14398892199772,14416758203597)⟩,⟨(161245502412737,161350903393411),(161437404361337,161542975940492)⟩⟩
private theorem minor310Cell19Weight4Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (855399481/10000000000 : ℝ)≤minorWeight p (167141/150000 : ℝ) (183541/150000 : ℝ) (183541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167141/150000:ℚ))
    (RatInterval.point_contains (183541/150000:ℚ)) (RatInterval.point_contains (183541/150000:ℚ))
  have h0 : (((855399481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight4Corner1.range
    (RatInterval.point (167141/150000:ℚ)) (RatInterval.point (183541/150000:ℚ))
    (RatInterval.point (183541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight4Corner2 : MinorBoxPowers := ⟨⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(14100865080462,14106969395293),(14100865080462,14106969395293)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(14398892199772,14416758203597),(14398892199772,14416758203597)⟩,⟨(161245502412737,161350903393411),(161437404361337,161542975940492)⟩⟩
private theorem minor310Cell19Weight4Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (855399481/10000000000 : ℝ)≤minorWeight p (183541/150000 : ℝ) (167141/150000 : ℝ) (183541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (183541/150000:ℚ))
    (RatInterval.point_contains (167141/150000:ℚ)) (RatInterval.point_contains (183541/150000:ℚ))
  have h0 : (((855399481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight4Corner2.range
    (RatInterval.point (183541/150000:ℚ)) (RatInterval.point (167141/150000:ℚ))
    (RatInterval.point (183541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight4Corner3 : MinorBoxPowers := ⟨⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(18982371403777,18997700371213),(18982371403777,18997700371213)⟩,⟨(16074356456520,16100328214347),(16074356456520,16100328214347)⟩,⟨(187531623088969,187660867092622),(187786888913161,187916368918643)⟩⟩
private theorem minor310Cell19Weight4Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (855399481/10000000000 : ℝ)≤minorWeight p (183541/150000 : ℝ) (183541/150000 : ℝ) (183541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (183541/150000:ℚ))
    (RatInterval.point_contains (183541/150000:ℚ)) (RatInterval.point_contains (183541/150000:ℚ))
  have h0 : (((855399481/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight4Corner3.range
    (RatInterval.point (183541/150000:ℚ)) (RatInterval.point (183541/150000:ℚ))
    (RatInterval.point (183541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight4 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167141/150000:ℚ), (183541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167141/150000:ℚ), (183541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167141/150000:ℚ), (183541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (855399481/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167141/150000:ℚ), (183541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight4Corner0Sound p hp) (minor310Cell19Weight4Corner1Sound p hp) (minor310Cell19Weight4Corner2Sound p hp) (minor310Cell19Weight4Corner3Sound p hp)


private def minor310Cell19Weight5Corner0 : MinorBoxPowers := ⟨⟨(4720372088733,4724831516326),(4720372088733,4724831516326)⟩,⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(7301519914293,7309308291288),(7301519914293,7309308291288)⟩,⟨(46148605686494,46165195476135),(46170148268111,46186750868093)⟩⟩
private theorem minor310Cell19Weight5Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (748775859/5000000000 : ℝ)≤minorWeight p (118459/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118459/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((748775859/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight5Corner0.range
    (RatInterval.point (118459/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight5Corner1 : MinorBoxPowers := ⟨⟨(4720372088733,4724831516326),(4720372088733,4724831516326)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(7837373656110,7843850301776),(7837373656110,7843850301776)⟩,⟨(52290926898248,52311261022340),(52314228878674,52334577544028)⟩⟩
private theorem minor310Cell19Weight5Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (748775859/5000000000 : ℝ)≤minorWeight p (118459/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118459/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((748775859/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight5Corner1.range
    (RatInterval.point (118459/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight5Corner2 : MinorBoxPowers := ⟨⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(8211664653468,8217151026492),(8211664653468,8217151026492)⟩,⟨(51798451549515,51818478924412),(51818000407393,51838039937810)⟩⟩
private theorem minor310Cell19Weight5Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (748775859/5000000000 : ℝ)≤minorWeight p (130859/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130859/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((748775859/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight5Corner2.range
    (RatInterval.point (130859/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight5Corner3 : MinorBoxPowers := ⟨⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(8814313318782,8818085103307),(8814313318782,8818085103307)⟩,⟨(58225284566229,58249397984894),(58246450629636,58270577791564)⟩⟩
private theorem minor310Cell19Weight5Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (748775859/5000000000 : ℝ)≤minorWeight p (130859/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130859/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((748775859/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight5Corner3.range
    (RatInterval.point (130859/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight5 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118459/150000:ℚ), (130859/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (748775859/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight5Corner0Sound p hp) (minor310Cell19Weight5Corner1Sound p hp) (minor310Cell19Weight5Corner2Sound p hp) (minor310Cell19Weight5Corner3Sound p hp)


private def minor310Cell19Weight6Corner0 : MinorBoxPowers := ⟨⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(9306390952411,9308658951072),(9306390952411,9308658951072)⟩,⟨(45680594594195,45696906665724),(45698566924571,45714889640148)⟩⟩
private theorem minor310Cell19Weight6Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (14372551/78125000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (130859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130859/150000:ℚ))
  have h0 : (((14372551/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight6Corner1 : MinorBoxPowers := ⟨⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(9989380860430,9989416838462),(9989380860430,9989416838462)⟩,⟨(51798451549515,51818478924412),(51818000407393,51838039937810)⟩⟩
private theorem minor310Cell19Weight6Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (14372551/78125000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (130859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130859/150000:ℚ))
  have h0 : (((14372551/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight6Corner2 : MinorBoxPowers := ⟨⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(9076828188975,9077934148322),(9076828188975,9077934148322)⟩,⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(9989380860430,9989416838462),(9989380860430,9989416838462)⟩,⟨(51798451549515,51818478924412),(51818000407393,51838039937810)⟩⟩
private theorem minor310Cell19Weight6Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (14372551/78125000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (130859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130859/150000:ℚ))
  have h0 : (((14372551/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight6Corner3 : MinorBoxPowers := ⟨⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(10984265601245,10985564404968),(10984265601245,10985564404968)⟩,⟨(6478362346508,6481900884149),(6478362346508,6481900884149)⟩,⟨(10719959695270,10722494948367),(10719959695270,10722494948367)⟩,⟨(58225284566229,58249397984894),(58246450629636,58270577791564)⟩⟩
private theorem minor310Cell19Weight6Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (14372551/78125000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (130859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130859/150000:ℚ))
  have h0 : (((14372551/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight6 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118459/150000:ℚ), (130859/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (14372551/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118459/150000:ℚ), (130859/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight6Corner0Sound p hp) (minor310Cell19Weight6Corner1Sound p hp) (minor310Cell19Weight6Corner2Sound p hp) (minor310Cell19Weight6Corner3Sound p hp)


private theorem minor310Cell19Weight7First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (36041/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (36041/150000 : ℝ)
  have h2 : (⟨(36041/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36041/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1529272081/2500000000000:ℚ), (1079247127/100000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14641/150000:ℚ) (6117088324,6174287293)) (right:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(20511541636233/2500000000000:ℚ), (82263939079123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) (right:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10256535454157/1250000000000:ℚ), (82371863791823/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(96493485552709/10000000000000:ℚ), (6074924954647/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(21462174379/2000000000000:ℚ), (1079247127/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) (right:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(448130201033/10000000000000:ℚ), (225562649543/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(96042360253623/10000000000000:ℚ), (96750669073319/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (96042360253623/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight7Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36041/150000 : ℝ)^p+(97/50 : ℝ)^p) (36041/150000 : ℝ) := by
  let v0 : ℝ := (36041/150000 : ℝ)
  have h0 : (⟨(36041/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36041/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(21462174379/2000000000000:ℚ), (1079247127/100000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) (right:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(20511541636233/2500000000000:ℚ), (82263939079123/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) (right:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82153477416827/10000000000000:ℚ), (82371863791823/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(24153122360547/2500000000000:ℚ), (6074924954647/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(448130201033/10000000000000:ℚ), (225562649543/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(48080682071551/5000000000000:ℚ), (96750669073319/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (48080682071551/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight7Data : MinorBoxPowers := ⟨⟨(107310871895,107924712700),(107310871895,107924712700)⟩,⟨(107310871895,107924712700),(107310871895,107924712700)⟩,⟨(82046166544932,82263939079123),(82046166544932,82263939079123)⟩,⟨(345513605316,349477732077),(345513605316,349477732077)⟩,⟨(348519249981763,348810247113466),(350084233787816,350376906552341)⟩⟩

private theorem minor310Cell19Weight7 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5013751/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight7First p hp y hy)
  have boundY : minorWeight p (36041/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (36041/150000 : ℝ) (36041/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (36041/150000 : ℝ) y,minorWeight_swap p (36041/150000 : ℝ) (36041/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36041/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (36041/150000:ℚ)) (RatInterval.point_contains (36041/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell19Weight7Data.range (RatInterval.point (36041/150000:ℚ)) (RatInterval.point (36041/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5013751/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight8First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(14641/150000 : ℝ)^p) (36041/150000 : ℝ) := by
  let v0 : ℝ := (14641/150000 : ℝ)
  have h0 : (⟨(14641/150000:ℚ), (14641/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14641/150000:ℚ)
  let v2 : ℝ := (36041/150000 : ℝ)
  have h2 : (⟨(36041/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36041/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(20511541636233/2500000000000:ℚ), (99562951082123/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) (right:=powerIntervalFromScaled (103/50:ℚ) (99275547736854,99562951082123)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1529272081/2500000000000:ℚ), (6174287293/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14641/150000:ℚ) (6117088324,6174287293)) (right:=powerIntervalFromScaled (14641/150000:ℚ) (6117088324,6174287293)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10256535454157/1250000000000:ℚ), (12446140671177/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(96493485552709/10000000000000:ℚ), (117491567935911/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(21462174379/2000000000000:ℚ), (1079247127/100000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) (right:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(448130201033/10000000000000:ℚ), (225562649543/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(96042360253623/10000000000000:ℚ), (58521718867439/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (96042360253623/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight8Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36041/150000 : ℝ)^p+(14641/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (36041/150000 : ℝ)
  have h0 : (⟨(36041/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36041/150000:ℚ)
  let v2 : ℝ := (14641/150000 : ℝ)
  have h2 : (⟨(14641/150000:ℚ), (14641/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14641/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(21462174379/2000000000000:ℚ), (1079247127/100000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) (right:=powerIntervalFromScaled (36041/150000:ℚ) (107310871895,107924712700)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1529272081/2500000000000:ℚ), (6174287293/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14641/150000:ℚ) (6117088324,6174287293)) (right:=powerIntervalFromScaled (14641/150000:ℚ) (6117088324,6174287293)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(113427960219/10000000000000:ℚ), (114098999993/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(133391281217/10000000000000:ℚ), (16829602499/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(20511541636233/2500000000000:ℚ), (82263939079123/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) (right:=powerIntervalFromScaled (97/50:ℚ) (82046166544932,82263939079123)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(85656197872909/2500000000000:ℚ), (68772653070147/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-171864937034759/5000000000000:ℚ), (-85622538667911/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-85622538667911/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight8Data : MinorBoxPowers := ⟨⟨(107310871895,107924712700),(107310871895,107924712700)⟩,⟨(82046166544932,82263939079123),(82046166544932,82263939079123)⟩,⟨(6117088324,6174287293),(6117088324,6174287293)⟩,⟨(4062923245620,4075346958808),(4062923245620,4075346958808)⟩,⟨(347797078608892,348087303066627),(349356766850398,349648660508726)⟩⟩

private theorem minor310Cell19Weight8 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(14641/150000 : ℝ)^p) : minorWeight p x y z≤(58587999/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14641/150000:ℚ), (36041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(14641/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight8First p hp y hy)
  have boundY : minorWeight p (36041/150000 : ℝ) y (14641/150000 : ℝ)≤minorWeight p (36041/150000 : ℝ) (97/50 : ℝ) (14641/150000 : ℝ) := by
    rw [minorWeight_swap p (36041/150000 : ℝ) y,minorWeight_swap p (36041/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(36041/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (36041/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (14641/150000:ℚ))
  have exactUpper : ((minor310Cell19Weight8Data.range (RatInterval.point (36041/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (14641/150000:ℚ))).hi:ℝ)≤
      (((58587999/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight9Corner0 : MinorBoxPowers := ⟨⟨(12309324364634,12312545859739),(12309324364634,12312545859739)⟩,⟨(12309324364634,12312545859739),(12309324364634,12312545859739)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(11663350411391,11669456082478),(11663350411391,11669456082478)⟩,⟨(130855978688609,130935088468226),(130985013452440,131064231600688)⟩⟩
private theorem minor310Cell19Weight9Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (76431591/1000000000 : ℝ)≤minorWeight p (160141/150000 : ℝ) (160141/150000 : ℝ) (190541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (160141/150000:ℚ))
    (RatInterval.point_contains (160141/150000:ℚ)) (RatInterval.point_contains (190541/150000:ℚ))
  have h0 : (((76431591/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight9Corner0.range
    (RatInterval.point (160141/150000:ℚ)) (RatInterval.point (160141/150000:ℚ))
    (RatInterval.point (190541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight9Corner1 : MinorBoxPowers := ⟨⟨(12309324364634,12312545859739),(12309324364634,12312545859739)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(14308521051962,14325968129021),(14308521051962,14325968129021)⟩,⟨(177213166184769,177332940118521),(177452695745231,177572687942904)⟩⟩
private theorem minor310Cell19Weight9Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (76431591/1000000000 : ℝ)≤minorWeight p (160141/150000 : ℝ) (190541/150000 : ℝ) (190541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (160141/150000:ℚ))
    (RatInterval.point_contains (190541/150000:ℚ)) (RatInterval.point_contains (190541/150000:ℚ))
  have h0 : (((76431591/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight9Corner1.range
    (RatInterval.point (160141/150000:ℚ)) (RatInterval.point (190541/150000:ℚ))
    (RatInterval.point (190541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight9Corner2 : MinorBoxPowers := ⟨⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(12309324364634,12312545859739),(12309324364634,12312545859739)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(14308521051962,14325968129021),(14308521051962,14325968129021)⟩,⟨(177213166184769,177332940118521),(177452695745231,177572687942904)⟩⟩
private theorem minor310Cell19Weight9Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (76431591/1000000000 : ℝ)≤minorWeight p (190541/150000 : ℝ) (160141/150000 : ℝ) (190541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (190541/150000:ℚ))
    (RatInterval.point_contains (160141/150000:ℚ)) (RatInterval.point_contains (190541/150000:ℚ))
  have h0 : (((76431591/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight9Corner2.range
    (RatInterval.point (190541/150000:ℚ)) (RatInterval.point (160141/150000:ℚ))
    (RatInterval.point (190541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight9Corner3 : MinorBoxPowers := ⟨⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(21378510684743,21398978180207),(21378510684743,21398978180207)⟩,⟨(17553598877943,17587226121180),(17553598877943,17587226121180)⟩,⟨(229125342618075,229294047511128),(229495118338983,229664182538970)⟩⟩
private theorem minor310Cell19Weight9Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (76431591/1000000000 : ℝ)≤minorWeight p (190541/150000 : ℝ) (190541/150000 : ℝ) (190541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (190541/150000:ℚ))
    (RatInterval.point_contains (190541/150000:ℚ)) (RatInterval.point_contains (190541/150000:ℚ))
  have h0 : (((76431591/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight9Corner3.range
    (RatInterval.point (190541/150000:ℚ)) (RatInterval.point (190541/150000:ℚ))
    (RatInterval.point (190541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight9 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(160141/150000:ℚ), (190541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(160141/150000:ℚ), (190541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(160141/150000:ℚ), (190541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (76431591/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(160141/150000:ℚ), (190541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight9Corner0Sound p hp) (minor310Cell19Weight9Corner1Sound p hp) (minor310Cell19Weight9Corner2Sound p hp) (minor310Cell19Weight9Corner3Sound p hp)


private def minor310Cell19Weight10Corner0 : MinorBoxPowers := ⟨⟨(4410806273872,4415349954229),(4410806273872,4415349954229)⟩,⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(6990295858705,6998785622843),(6990295858705,6998785622843)⟩,⟨(45421972253971,45438131341808),(45447416606748,45463590730437)⟩⟩
private theorem minor310Cell19Weight10Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1419923889/10000000000 : ℝ)≤minorWeight p (38653/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (38653/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1419923889/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight10Corner0.range
    (RatInterval.point (38653/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight10Corner1 : MinorBoxPowers := ⟨⟨(4410806273872,4415349954229),(4410806273872,4415349954229)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(7774076349906,7780714565844),(7774076349906,7780714565844)⟩,⟨(54699182231273,54721031912084),(54728083054860,54749951077120)⟩⟩
private theorem minor310Cell19Weight10Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1419923889/10000000000 : ℝ)≤minorWeight p (38653/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (38653/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1419923889/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight10Corner1.range
    (RatInterval.point (38653/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight10Corner2 : MinorBoxPowers := ⟨⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(8244088447045,8249486282322),(8244088447045,8249486282322)⟩,⟨(53383928107777,53404946914046),(53406747482324,53427780639660)⟩⟩
private theorem minor310Cell19Weight10Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1419923889/10000000000 : ℝ)≤minorWeight p (44453/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (44453/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1419923889/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight10Corner2.range
    (RatInterval.point (44453/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight10Corner3 : MinorBoxPowers := ⟨⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(9168449278565,9171147901445),(9168449278565,9171147901445)⟩,⟨(63256776978119,63284206877775),(63282774523524,63310221810457)⟩⟩
private theorem minor310Cell19Weight10Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1419923889/10000000000 : ℝ)≤minorWeight p (44453/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (44453/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1419923889/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight10Corner3.range
    (RatInterval.point (44453/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight10 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38653/50000:ℚ), (44453/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1419923889/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight10Corner0Sound p hp) (minor310Cell19Weight10Corner1Sound p hp) (minor310Cell19Weight10Corner2Sound p hp) (minor310Cell19Weight10Corner3Sound p hp)


private def minor310Cell19Weight11Corner0 : MinorBoxPowers := ⟨⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(8970320432600,8973625272296),(8970320432600,8973625272296)⟩,⟨(44203145398377,44218588204582),(44222941135105,44238395512337)⟩⟩
private theorem minor310Cell19Weight11Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (875906369/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (44453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44453/50000:ℚ))
  have h0 : (((875906369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight11Corner1 : MinorBoxPowers := ⟨⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(9976109357275,9976190246019),(9976109357275,9976190246019)⟩,⟨(53383928107777,53404946914046),(53406747482324,53427780639660)⟩⟩
private theorem minor310Cell19Weight11Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (875906369/5000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (44453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44453/50000:ℚ))
  have h0 : (((875906369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight11Corner2 : MinorBoxPowers := ⟨⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(8637950711893,8639541759493),(8637950711893,8639541759493)⟩,⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(9976109357275,9976190246019),(9976109357275,9976190246019)⟩,⟨(53383928107777,53404946914046),(53406747482324,53427780639660)⟩⟩
private theorem minor310Cell19Weight11Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (875906369/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (44453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44453/50000:ℚ))
  have h0 : (((875906369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight11Corner3 : MinorBoxPowers := ⟨⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(11500410392969,11502435420224),(11500410392969,11502435420224)⟩,⟨(6880195936586,6883432882010),(6880195936586,6883432882010)⟩,⟨(11090765304408,11094671439679),(11090765304408,11094671439679)⟩,⟨(63256776978119,63284206877775),(63282774523524,63310221810457)⟩⟩
private theorem minor310Cell19Weight11Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (875906369/5000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (44453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44453/50000:ℚ))
  have h0 : (((875906369/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight11 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38653/50000:ℚ), (44453/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (875906369/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(38653/50000:ℚ), (44453/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight11Corner0Sound p hp) (minor310Cell19Weight11Corner1Sound p hp) (minor310Cell19Weight11Corner2Sound p hp) (minor310Cell19Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell19Weight12First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (13597/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (13597/50000 : ℝ)
  have h2 : (⟨(13597/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13597/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1757493137/10000000000000:ℚ), (39978505287/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3297/50000:ℚ) (1757493137,1776712029)) (right:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(39041992951791/5000000000000:ℚ), (78286361307879/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) (right:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78085743396719/10000000000000:ℚ), (78446275329027/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91828834234541/10000000000000:ℚ), (23141651222063/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(9942702703/625000000000:ℚ), (39978505287/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) (right:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(664331623803/10000000000000:ℚ), (668440608399/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45580196813071/5000000000000:ℚ), (91902273264449/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45580196813071/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight12Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13597/50000 : ℝ)^p+(191/100 : ℝ)^p) (13597/50000 : ℝ) := by
  let v0 : ℝ := (13597/50000 : ℝ)
  have h0 : (⟨(13597/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13597/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(9942702703/625000000000:ℚ), (39978505287/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) (right:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(39041992951791/5000000000000:ℚ), (78286361307879/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) (right:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7824306914683/1000000000000:ℚ), (78446275329027/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1437716395573/156250000000:ℚ), (23141651222063/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(664331623803/10000000000000:ℚ), (668440608399/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(91345408708273/10000000000000:ℚ), (91902273264449/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (91345408708273/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight12Data : MinorBoxPowers := ⟨⟨(159083243248,159914021148),(159083243248,159914021148)⟩,⟨(159083243248,159914021148),(159083243248,159914021148)⟩,⟨(78083985903582,78286361307879),(78083985903582,78286361307879)⟩,⟨(462760732647,467606689245),(462760732647,467606689245)⟩,⟨(321415306605869,321677552413896),(322826121147733,323089850629478)⟩⟩

private theorem minor310Cell19Weight12 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(2909673/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight12First p hp y hy)
  have boundY : minorWeight p (13597/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (13597/50000 : ℝ) (13597/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (13597/50000 : ℝ) y,minorWeight_swap p (13597/50000 : ℝ) (13597/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13597/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (13597/50000:ℚ)) (RatInterval.point_contains (13597/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell19Weight12Data.range (RatInterval.point (13597/50000:ℚ)) (RatInterval.point (13597/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((2909673/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight13First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3297/50000 : ℝ)^p) (13597/50000 : ℝ) := by
  let v0 : ℝ := (3297/50000 : ℝ)
  have h0 : (⟨(3297/50000:ℚ), (3297/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3297/50000:ℚ)
  let v2 : ℝ := (13597/50000 : ℝ)
  have h2 : (⟨(13597/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13597/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(39041992951791/5000000000000:ℚ), (104247389833803/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) (right:=powerIntervalFromScaled (209/100:ℚ) (103940452862972,104247389833803)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1757493137/10000000000000:ℚ), (1776712029/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3297/50000:ℚ) (1757493137,1776712029)) (right:=powerIntervalFromScaled (3297/50000:ℚ) (1757493137,1776712029)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78085743396719/10000000000000:ℚ), (13031145818229/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91828834234541/10000000000000:ℚ), (61507008262041/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(9942702703/625000000000:ℚ), (39978505287/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) (right:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(664331623803/10000000000000:ℚ), (668440608399/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(45580196813071/5000000000000:ℚ), (122349684900279/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (45580196813071/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight13Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13597/50000 : ℝ)^p+(3297/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (13597/50000 : ℝ)
  have h0 : (⟨(13597/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13597/50000:ℚ)
  let v2 : ℝ := (3297/50000 : ℝ)
  have h2 : (⟨(3297/50000:ℚ), (3297/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3297/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9942702703/625000000000:ℚ), (39978505287/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) (right:=powerIntervalFromScaled (13597/50000:ℚ) (159083243248,159914021148)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1757493137/10000000000000:ℚ), (1776712029/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3297/50000:ℚ) (1757493137,1776712029)) (right:=powerIntervalFromScaled (3297/50000:ℚ) (1757493137,1776712029)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(32168147277/2000000000000:ℚ), (161690733177/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(47287176497/2500000000000:ℚ), (190795065149/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(39041992951791/5000000000000:ℚ), (78286361307879/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) (right:=powerIntervalFromScaled (191/100:ℚ) (78083985903582,78286361307879)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(163039362566679/5000000000000:ℚ), (65447398053387/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-327047841560947/10000000000000:ℚ), (-325887930068209/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-325887930068209/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight13Data : MinorBoxPowers := ⟨⟨(159083243248,159914021148),(159083243248,159914021148)⟩,⟨(78083985903582,78286361307879),(78083985903582,78286361307879)⟩,⟨(1757493137,1776712029),(1757493137,1776712029)⟩,⟨(4616338252639,4628450223669),(4616338252639,4628450223669)⟩,⟨(320329192923964,320590297519999),(321732460938587,321995040153133)⟩⟩

private theorem minor310Cell19Weight13 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3297/50000 : ℝ)^p) : minorWeight p x y z≤(144490429/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3297/50000:ℚ), (13597/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3297/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight13First p hp y hy)
  have boundY : minorWeight p (13597/50000 : ℝ) y (3297/50000 : ℝ)≤minorWeight p (13597/50000 : ℝ) (191/100 : ℝ) (3297/50000 : ℝ) := by
    rw [minorWeight_swap p (13597/50000 : ℝ) y,minorWeight_swap p (13597/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(13597/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (13597/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (3297/50000:ℚ))
  have exactUpper : ((minor310Cell19Weight13Data.range (RatInterval.point (13597/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (3297/50000:ℚ))).hi:ℝ)≤
      (((144490429/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight14Corner0 : MinorBoxPowers := ⟨⟨(10680330635200,10681216018827),(10680330635200,10681216018827)⟩,⟨(10680330635200,10681216018827),(10680330635200,10681216018827)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(10499497550193,10501238408008),(10499497550193,10501238408008)⟩,⟨(127695938854810,127772404119383),(127829757525249,127906334407673)⟩⟩
private theorem minor310Cell19Weight14Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (137142203/2000000000 : ℝ)≤minorWeight p (51047/50000 : ℝ) (51047/50000 : ℝ) (65847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51047/50000:ℚ))
    (RatInterval.point_contains (51047/50000:ℚ)) (RatInterval.point_contains (65847/50000:ℚ))
  have h0 : (((137142203/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight14Corner0.range
    (RatInterval.point (51047/50000:ℚ)) (RatInterval.point (51047/50000:ℚ))
    (RatInterval.point (65847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight14Corner1 : MinorBoxPowers := ⟨⟨(10680330635200,10681216018827),(10680330635200,10681216018827)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(14164259057852,14181041437276),(14164259057852,14181041437276)⟩,⟨(196955941356903,197093951748423),(197260131042266,197398426182647)⟩⟩
private theorem minor310Cell19Weight14Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (137142203/2000000000 : ℝ)≤minorWeight p (51047/50000 : ℝ) (65847/50000 : ℝ) (65847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51047/50000:ℚ))
    (RatInterval.point_contains (65847/50000:ℚ)) (RatInterval.point_contains (65847/50000:ℚ))
  have h0 : (((137142203/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight14Corner1.range
    (RatInterval.point (51047/50000:ℚ)) (RatInterval.point (65847/50000:ℚ))
    (RatInterval.point (65847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight14Corner2 : MinorBoxPowers := ⟨⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(10680330635200,10681216018827),(10680330635200,10681216018827)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(14164259057852,14181041437276),(14164259057852,14181041437276)⟩,⟨(196955941356903,197093951748423),(197260131042266,197398426182647)⟩⟩
private theorem minor310Cell19Weight14Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (137142203/2000000000 : ℝ)≤minorWeight p (65847/50000 : ℝ) (51047/50000 : ℝ) (65847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65847/50000:ℚ))
    (RatInterval.point_contains (51047/50000:ℚ)) (RatInterval.point_contains (65847/50000:ℚ))
  have h0 : (((137142203/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight14Corner2.range
    (RatInterval.point (65847/50000:ℚ)) (RatInterval.point (51047/50000:ℚ))
    (RatInterval.point (65847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight14Corner3 : MinorBoxPowers := ⟨⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(23974059602303,24000475420976),(23974059602303,24000475420976)⟩,⟨(19108174814923,19150306700244),(19108174814923,19150306700244)⟩,⟨(277928182025729,278145442964527),(278444425494967,278662211528057)⟩⟩
private theorem minor310Cell19Weight14Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (137142203/2000000000 : ℝ)≤minorWeight p (65847/50000 : ℝ) (65847/50000 : ℝ) (65847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65847/50000:ℚ))
    (RatInterval.point_contains (65847/50000:ℚ)) (RatInterval.point_contains (65847/50000:ℚ))
  have h0 : (((137142203/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight14Corner3.range
    (RatInterval.point (65847/50000:ℚ)) (RatInterval.point (65847/50000:ℚ))
    (RatInterval.point (65847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight14 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51047/50000:ℚ), (65847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(51047/50000:ℚ), (65847/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51047/50000:ℚ), (65847/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (137142203/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51047/50000:ℚ), (65847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight14Corner0Sound p hp) (minor310Cell19Weight14Corner1Sound p hp) (minor310Cell19Weight14Corner2Sound p hp) (minor310Cell19Weight14Corner3Sound p hp)


private def minor310Cell19Weight15Corner0 : MinorBoxPowers := ⟨⟨(4115453148393,4120051751008),(4115453148393,4120051751008)⟩,⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(6686720098432,6695848860116),(6686720098432,6695848860116)⟩,⟨(44840639987556,44856456465125),(44869913061862,44885746749437)⟩⟩
private theorem minor310Cell19Weight15Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (335762989/2500000000 : ℝ)≤minorWeight p (113459/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (113459/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((335762989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight15Corner0.range
    (RatInterval.point (113459/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight15Corner1 : MinorBoxPowers := ⟨⟨(4115453148393,4120051751008),(4115453148393,4120051751008)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(7705187263269,7711999342037),(7705187263269,7711999342037)⟩,⟨(57312197019383,57335719296006),(57347186212578,57370731078864)⟩⟩
private theorem minor310Cell19Weight15Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (335762989/2500000000 : ℝ)≤minorWeight p (113459/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (113459/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((335762989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight15Corner1.range
    (RatInterval.point (113459/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight15Corner2 : MinorBoxPowers := ⟨⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(8270799819908,8276124392074),(8270799819908,8276124392074)⟩,⟨(55150334897791,55172471303821),(55176415996511,55198569004709)⟩⟩
private theorem minor310Cell19Weight15Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (335762989/2500000000 : ℝ)≤minorWeight p (135859/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (135859/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((335762989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight15Corner2.range
    (RatInterval.point (135859/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight15Corner3 : MinorBoxPowers := ⟨⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(9530541205746,9532094764932),(9530541205746,9532094764932)⟩,⟨(68639009646242,68670091333476),(68670363306972,68701466565993)⟩⟩
private theorem minor310Cell19Weight15Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (335762989/2500000000 : ℝ)≤minorWeight p (135859/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (135859/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((335762989/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight15Corner3.range
    (RatInterval.point (135859/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight15 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(113459/150000:ℚ), (135859/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (335762989/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight15Corner0Sound p hp) (minor310Cell19Weight15Corner1Sound p hp) (minor310Cell19Weight15Corner2Sound p hp) (minor310Cell19Weight15Corner3Sound p hp)


private def minor310Cell19Weight16Corner0 : MinorBoxPowers := ⟨⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(8641352761854,8645631318245),(8641352761854,8645631318245)⟩,⟨(42886464164732,42901142070316),(42907659373625,42922349517647)⟩⟩
private theorem minor310Cell19Weight16Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1669373007/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (135859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135859/150000:ℚ))
  have h0 : (((1669373007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight16Corner1 : MinorBoxPowers := ⟨⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(9957533777084,9957677425330),(9957533777084,9957677425330)⟩,⟨(55150334897791,55172471303821),(55176415996511,55198569004709)⟩⟩
private theorem minor310Cell19Weight16Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1669373007/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (135859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135859/150000:ℚ))
  have h0 : (((1669373007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight16Corner2 : MinorBoxPowers := ⟨⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(8213846347363,8215879539200),(8213846347363,8215879539200)⟩,⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(9957533777084,9957677425330),(9957533777084,9957677425330)⟩,⟨(55150334897791,55172471303821),(55176415996511,55198569004709)⟩⟩
private theorem minor310Cell19Weight16Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1669373007/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (135859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135859/150000:ℚ))
  have h0 : (((1669373007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight16Corner3 : MinorBoxPowers := ⟨⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(12032931047975,12035735957858),(12032931047975,12035735957858)⟩,⟨(7298791397058,7301682808091),(7298791397058,7301682808091)⟩,⟨(11468837388156,11474184847481),(11468837388156,11474184847481)⟩,⟨(68639009646242,68670091333476),(68670363306972,68701466565993)⟩⟩
private theorem minor310Cell19Weight16Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1669373007/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (135859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135859/150000:ℚ))
  have h0 : (((1669373007/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight16 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(113459/150000:ℚ), (135859/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1669373007/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(113459/150000:ℚ), (135859/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight16Corner0Sound p hp) (minor310Cell19Weight16Corner1Sound p hp) (minor310Cell19Weight16Corner2Sound p hp) (minor310Cell19Weight16Corner3Sound p hp)


private theorem minor310Cell19Weight17First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (45541/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (45541/150000 : ℝ)
  have h2 : (⟨(45541/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45541/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(219361887/10000000000000:ℚ), (226892792601/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5141/150000:ℚ) (219361887,222341921)) (right:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2970197447889/400000000000:ℚ), (37221336652901/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) (right:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9281894444889/1250000000000:ℚ), (74669566098403/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17464812587503/2000000000000:ℚ), (22027521999029/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11290676131/500000000000:ℚ), (226892792601/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) (right:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(942997270461/10000000000000:ℚ), (948411873073/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43187825532221/5000000000000:ℚ), (17433418145131/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43187825532221/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight17Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45541/150000 : ℝ)^p+(47/25 : ℝ)^p) (45541/150000 : ℝ) := by
  let v0 : ℝ := (45541/150000 : ℝ)
  have h0 : (⟨(45541/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45541/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(11290676131/500000000000:ℚ), (226892792601/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) (right:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2970197447889/400000000000:ℚ), (37221336652901/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) (right:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14896149943969/2000000000000:ℚ), (74669566098403/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(87589361670537/10000000000000:ℚ), (22027521999029/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(942997270461/10000000000000:ℚ), (948411873073/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10830118724683/1250000000000:ℚ), (17433418145131/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10830118724683/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight17Data : MinorBoxPowers := ⟨⟨(225813522620,226892792601),(225813522620,226892792601)⟩,⟨(225813522620,226892792601),(225813522620,226892792601)⟩,⟨(74254936197225,74442673305802),(74254936197225,74442673305802)⟩,⟨(600142905693,605893350445),(600142905693,605893350445)⟩,⟨(296299215243453,296535297966843),(297569497622614,297806891898164)⟩⟩

private theorem minor310Cell19Weight17 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(204487/100000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight17First p hp y hy)
  have boundY : minorWeight p (45541/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (45541/150000 : ℝ) (45541/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (45541/150000 : ℝ) y,minorWeight_swap p (45541/150000 : ℝ) (45541/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45541/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (45541/150000:ℚ)) (RatInterval.point_contains (45541/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell19Weight17Data.range (RatInterval.point (45541/150000:ℚ)) (RatInterval.point (45541/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((204487/100000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight18First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5141/150000 : ℝ)^p) (45541/150000 : ℝ) := by
  let v0 : ℝ := (5141/150000 : ℝ)
  have h0 : (⟨(5141/150000:ℚ), (5141/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5141/150000:ℚ)
  let v2 : ℝ := (45541/150000 : ℝ)
  have h2 : (⟨(45541/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45541/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2970197447889/400000000000:ℚ), (109080730514647/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) (right:=powerIntervalFromScaled (53/25:ℚ) (108753362676522,109080730514647)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(219361887/10000000000000:ℚ), (222341921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5141/150000:ℚ) (219361887,222341921)) (right:=powerIntervalFromScaled (5141/150000:ℚ) (219361887,222341921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9281894444889/1250000000000:ℚ), (13635119107071/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17464812587503/2000000000000:ℚ), (128715524370751/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(11290676131/500000000000:ℚ), (226892792601/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) (right:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(942997270461/10000000000000:ℚ), (948411873073/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43187825532221/5000000000000:ℚ), (12777252710029/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43187825532221/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight18Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45541/150000 : ℝ)^p+(5141/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (45541/150000 : ℝ)
  have h0 : (⟨(45541/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45541/150000:ℚ)
  let v2 : ℝ := (5141/150000 : ℝ)
  have h2 : (⟨(5141/150000:ℚ), (5141/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5141/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11290676131/500000000000:ℚ), (226892792601/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) (right:=powerIntervalFromScaled (45541/150000:ℚ) (225813522620,226892792601)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(219361887/10000000000000:ℚ), (222341921/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5141/150000:ℚ) (219361887,222341921)) (right:=powerIntervalFromScaled (5141/150000:ℚ) (219361887,222341921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(226032884507/10000000000000:ℚ), (113557567261/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(13290733609/500000000000:ℚ), (16749741171/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2970197447889/400000000000:ℚ), (37221336652901/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) (right:=powerIntervalFromScaled (47/25:ℚ) (74254936197225,74442673305802)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(310088613559611/10000000000000:ℚ), (311170374418253/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-310904559746073/10000000000000:ℚ), (-2478564941607/80000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-2478564941607/80000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight18Data : MinorBoxPowers := ⟨⟨(225813522620,226892792601),(225813522620,226892792601)⟩,⟨(74254936197225,74442673305802),(74254936197225,74442673305802)⟩,⟨(219361887,222341921),(219361887,222341921)⟩,⟨(5159808700119,5171395150676),(5159808700119,5171395150676)⟩,⟨(294793005095815,295027534335042),(296053470377578,296289299519917)⟩⟩

private theorem minor310Cell19Weight18 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5141/150000 : ℝ)^p) : minorWeight p x y z≤(175424623/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5141/150000:ℚ), (45541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5141/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight18First p hp y hy)
  have boundY : minorWeight p (45541/150000 : ℝ) y (5141/150000 : ℝ)≤minorWeight p (45541/150000 : ℝ) (47/25 : ℝ) (5141/150000 : ℝ) := by
    rw [minorWeight_swap p (45541/150000 : ℝ) y,minorWeight_swap p (45541/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(45541/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (45541/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (5141/150000:ℚ))
  have exactUpper : ((minor310Cell19Weight18Data.range (RatInterval.point (45541/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (5141/150000:ℚ))).hi:ℝ)≤
      (((175424623/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight19Corner0 : MinorBoxPowers := ⟨⟨(9204601560985,9205561223308),(9204601560985,9205561223308)⟩,⟨(9204601560985,9205561223308),(9204601560985,9205561223308)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(9403439291074,9405400179169),(9403439291074,9405400179169)⟩,⟨(126994905682682,127070786756909),(127161459949745,127237479735998)⟩⟩
private theorem minor310Cell19Weight19Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (617519619/10000000000 : ℝ)≤minorWeight p (146141/150000 : ℝ) (146141/150000 : ℝ) (204541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (146141/150000:ℚ))
    (RatInterval.point_contains (146141/150000:ℚ)) (RatInterval.point_contains (204541/150000:ℚ))
  have h0 : (((617519619/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight19Corner0.range
    (RatInterval.point (146141/150000:ℚ)) (RatInterval.point (146141/150000:ℚ))
    (RatInterval.point (204541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight19Corner1 : MinorBoxPowers := ⟨⟨(9204601560985,9205561223308),(9204601560985,9205561223308)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(13966353798822,13982232493813),(13966353798822,13982232493813)⟩,⟨(220904902243682,221065656100462),(221305052526991,221466191775147)⟩⟩
private theorem minor310Cell19Weight19Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (617519619/10000000000 : ℝ)≤minorWeight p (146141/150000 : ℝ) (204541/150000 : ℝ) (204541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (146141/150000:ℚ))
    (RatInterval.point_contains (204541/150000:ℚ)) (RatInterval.point_contains (204541/150000:ℚ))
  have h0 : (((617519619/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight19Corner1.range
    (RatInterval.point (146141/150000:ℚ)) (RatInterval.point (204541/150000:ℚ))
    (RatInterval.point (204541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight19Corner2 : MinorBoxPowers := ⟨⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(9204601560985,9205561223308),(9204601560985,9205561223308)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(13966353798822,13982232493813),(13966353798822,13982232493813)⟩,⟨(220904902243682,221065656100462),(221305052526991,221466191775147)⟩⟩
private theorem minor310Cell19Weight19Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (617519619/10000000000 : ℝ)≤minorWeight p (204541/150000 : ℝ) (146141/150000 : ℝ) (204541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (204541/150000:ℚ))
    (RatInterval.point_contains (146141/150000:ℚ)) (RatInterval.point_contains (204541/150000:ℚ))
  have h0 : (((617519619/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight19Corner2.range
    (RatInterval.point (204541/150000:ℚ)) (RatInterval.point (146141/150000:ℚ))
    (RatInterval.point (204541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight19Corner3 : MinorBoxPowers := ⟨⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(26777660549132,26810899722906),(26777660549132,26810899722906)⟩,⟨(20739047219486,20790566032213),(20739047219486,20790566032213)⟩,⟨(334866391337094,335142841269048),(335567151449787,335844344901835)⟩⟩
private theorem minor310Cell19Weight19Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (617519619/10000000000 : ℝ)≤minorWeight p (204541/150000 : ℝ) (204541/150000 : ℝ) (204541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (204541/150000:ℚ))
    (RatInterval.point_contains (204541/150000:ℚ)) (RatInterval.point_contains (204541/150000:ℚ))
  have h0 : (((617519619/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight19Corner3.range
    (RatInterval.point (204541/150000:ℚ)) (RatInterval.point (204541/150000:ℚ))
    (RatInterval.point (204541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight19 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(146141/150000:ℚ), (204541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(146141/150000:ℚ), (204541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(146141/150000:ℚ), (204541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (617519619/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(146141/150000:ℚ), (204541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight19Corner0Sound p hp) (minor310Cell19Weight19Corner1Sound p hp) (minor310Cell19Weight19Corner2Sound p hp) (minor310Cell19Weight19Corner3Sound p hp)


private def minor310Cell19Weight20Corner0 : MinorBoxPowers := ⟨⟨(3833951851932,3838577996040),(3833951851932,3838577996040)⟩,⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(6390742943395,6400449821408),(6390742943395,6400449821408)⟩,⟨(44401296114744,44416854838082),(44434357717405,44449935801876)⟩⟩
private theorem minor310Cell19Weight20Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (2027889/16000000 : ℝ)≤minorWeight p (110959/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (110959/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((2027889/16000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight20Corner0.range
    (RatInterval.point (110959/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight20Corner1 : MinorBoxPowers := ⟨⟨(3833951851932,3838577996040),(3833951851932,3838577996040)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(7630730092440,7637727744321),(7630730092440,7637727744321)⟩,⟨(60139285543112,60164648972015),(60180903267145,60206294036883)⟩⟩
private theorem minor310Cell19Weight20Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (2027889/16000000 : ℝ)≤minorWeight p (110959/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (110959/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((2027889/16000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight20Corner1.range
    (RatInterval.point (110959/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight20Corner2 : MinorBoxPowers := ⟨⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(8291790257728,8297057053310),(8291790257728,8297057053310)⟩,⟨(57105186767183,57128575497092),(57134530584998,57157938234508)⟩⟩
private theorem minor310Cell19Weight20Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (2027889/16000000 : ℝ)≤minorWeight p (138359/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (138359/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((2027889/16000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight20Corner2.range
    (RatInterval.point (138359/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight20Corner3 : MinorBoxPowers := ⟨⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(9900635027927,9900970184988),(9900635027927,9900970184988)⟩,⟨(74390668667942,74425762430104),(74427939745651,74463059856444)⟩⟩
private theorem minor310Cell19Weight20Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (2027889/16000000 : ℝ)≤minorWeight p (138359/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (138359/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((2027889/16000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight20Corner3.range
    (RatInterval.point (138359/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight20 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(110959/150000:ℚ), (138359/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2027889/16000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight20Corner0Sound p hp) (minor310Cell19Weight20Corner1Sound p hp) (minor310Cell19Weight20Corner2Sound p hp) (minor310Cell19Weight20Corner3Sound p hp)


private def minor310Cell19Weight21Corner0 : MinorBoxPowers := ⟨⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(8319447572772,8324637966867),(8319447572772,8324637966867)⟩,⟨(41724880602023,41738891592100),(41747076076337,41761099739198)⟩⟩
private theorem minor310Cell19Weight21Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (79597941/500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (138359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138359/150000:ℚ))
  have h0 : (((79597941/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight21Corner1 : MinorBoxPowers := ⟨⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(9933658654139,9933882794972),(9933658654139,9933882794972)⟩,⟨(57105186767183,57128575497092),(57134530584998,57157938234508)⟩⟩
private theorem minor310Cell19Weight21Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (79597941/500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (138359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138359/150000:ℚ))
  have h0 : (((79597941/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight21Corner2 : MinorBoxPowers := ⟨⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(7804241680818,7806675783180),(7804241680818,7806675783180)⟩,⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(9933658654139,9933882794972),(9933658654139,9933882794972)⟩,⟨(57105186767183,57128575497092),(57134530584998,57157938234508)⟩⟩
private theorem minor310Cell19Weight21Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (79597941/500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (138359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138359/150000:ℚ))
  have h0 : (((79597941/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight21Corner3 : MinorBoxPowers := ⟨⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(12582104343248,12585744654205),(12582104343248,12585744654205)⟩,⟨(7734520131446,7737019822886),(7734520131446,7737019822886)⟩,⟨(11854212492720,11861072913052),(11854212492720,11861072913052)⟩,⟨(74390668667942,74425762430104),(74427939745651,74463059856444)⟩⟩
private theorem minor310Cell19Weight21Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (79597941/500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (138359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138359/150000:ℚ))
  have h0 : (((79597941/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight21 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(110959/150000:ℚ), (138359/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (79597941/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(110959/150000:ℚ), (138359/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight21Corner0Sound p hp) (minor310Cell19Weight21Corner1Sound p hp) (minor310Cell19Weight21Corner2Sound p hp) (minor310Cell19Weight21Corner3Sound p hp)


private theorem minor310Cell19Weight22First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (50291/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (50291/150000 : ℝ)
  have h2 : (⟨(50291/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50291/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60693/10000000000000:ℚ), (155466659619/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (391/150000:ℚ) (60693,62158)) (right:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35278280884391/5000000000000:ℚ), (70730397097237/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) (right:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2822262473179/400000000000:ℚ), (2841653216659/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41487258355731/5000000000000:ℚ), (83828769891441/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154788561203/5000000000000:ℚ), (155466659619/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) (right:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1292794063167/10000000000000:ℚ), (259940254883/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81674815437047/10000000000000:ℚ), (41267987914137/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81674815437047/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight22Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((50291/150000 : ℝ)^p+(37/20 : ℝ)^p) (50291/150000 : ℝ) := by
  let v0 : ℝ := (50291/150000 : ℝ)
  have h0 : (⟨(50291/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50291/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(154788561203/5000000000000:ℚ), (155466659619/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) (right:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35278280884391/5000000000000:ℚ), (70730397097237/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) (right:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17716534722797/2500000000000:ℚ), (2841653216659/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83338579336037/10000000000000:ℚ), (83828769891441/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1292794063167/10000000000000:ℚ), (259940254883/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(41019439030811/5000000000000:ℚ), (41267987914137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (41019439030811/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight22Data : MinorBoxPowers := ⟨⟨(309577122406,310933319238),(309577122406,310933319238)⟩,⟨(309577122406,310933319238),(309577122406,310933319238)⟩,⟨(70556561768782,70730397097237),(70556561768782,70730397097237)⟩,⟨(758475695701,765135719324),(758475695701,765135719324)⟩,⟨(273084618799484,273296964179070),(274227054859869,274440557848809)⟩⟩

private theorem minor310Cell19Weight22 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(5603653/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight22First p hp y hy)
  have boundY : minorWeight p (50291/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (50291/150000 : ℝ) (50291/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (50291/150000 : ℝ) y,minorWeight_swap p (50291/150000 : ℝ) (50291/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(50291/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (50291/150000:ℚ)) (RatInterval.point_contains (50291/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell19Weight22Data.range (RatInterval.point (50291/150000:ℚ)) (RatInterval.point (50291/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((5603653/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight23First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(391/150000 : ℝ)^p) (50291/150000 : ℝ) := by
  let v0 : ℝ := (391/150000 : ℝ)
  have h0 : (⟨(391/150000:ℚ), (391/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (391/150000:ℚ)
  let v2 : ℝ := (50291/150000 : ℝ)
  have h2 : (⟨(50291/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50291/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35278280884391/5000000000000:ℚ), (22813099685113/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) (right:=powerIntervalFromScaled (43/20:ℚ) (113716778681731,114065498425565)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60693/10000000000000:ℚ), (31079/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (391/150000:ℚ) (60693,62158)) (right:=powerIntervalFromScaled (391/150000:ℚ) (60693,62158)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2822262473179/400000000000:ℚ), (114065498487723/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41487258355731/5000000000000:ℚ), (67298644107757/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(154788561203/5000000000000:ℚ), (155466659619/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) (right:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1292794063167/10000000000000:ℚ), (259940254883/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81674815437047/10000000000000:ℚ), (133304494152347/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81674815437047/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight23Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((50291/150000 : ℝ)^p+(391/150000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (50291/150000 : ℝ)
  have h0 : (⟨(50291/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50291/150000:ℚ)
  let v2 : ℝ := (391/150000 : ℝ)
  have h2 : (⟨(391/150000:ℚ), (391/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (391/150000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(154788561203/5000000000000:ℚ), (155466659619/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) (right:=powerIntervalFromScaled (50291/150000:ℚ) (309577122406,310933319238)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(60693/10000000000000:ℚ), (31079/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (391/150000:ℚ) (60693,62158)) (right:=powerIntervalFromScaled (391/150000:ℚ) (60693,62158)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(309577183099/10000000000000:ℚ), (77733345349/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(91015691831/2500000000000:ℚ), (11465668439/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35278280884391/5000000000000:ℚ), (70730397097237/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) (right:=powerIntervalFromScaled (37/20:ℚ) (70556561768782,70730397097237)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(294644201946433/10000000000000:ℚ), (295653059866451/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-295288997099127/10000000000000:ℚ), (-58855460111277/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-58855460111277/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight23Data : MinorBoxPowers := ⟨⟨(309577122406,310933319238),(309577122406,310933319238)⟩,⟨(70556561768782,70730397097237),(70556561768782,70730397097237)⟩,⟨(60693,62158),(60693,62158)⟩,⟨(5691588248510,5702472387907),(5691588248510,5702472387907)⟩,⟨(271086037112721,271296360073342),(272216313437893,272427779731518)⟩⟩

private theorem minor310Cell19Weight23 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(391/150000 : ℝ)^p) : minorWeight p x y z≤(26294569/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(391/150000:ℚ), (50291/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(391/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight23First p hp y hy)
  have boundY : minorWeight p (50291/150000 : ℝ) y (391/150000 : ℝ)≤minorWeight p (50291/150000 : ℝ) (37/20 : ℝ) (391/150000 : ℝ) := by
    rw [minorWeight_swap p (50291/150000 : ℝ) y,minorWeight_swap p (50291/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(50291/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (50291/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (391/150000:ℚ))
  have exactUpper : ((minor310Cell19Weight23Data.range (RatInterval.point (50291/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (391/150000:ℚ))).hi:ℝ)≤
      (((26294569/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell19Weight24Corner0 : MinorBoxPowers := ⟨⟨(7874392867428,7876760186540),(7874392867428,7876760186540)⟩,⟨(7874392867428,7876760186540),(7874392867428,7876760186540)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(8374882305762,8379918630330),(8374882305762,8379918630330)⟩,⟨(128704183743192,128781490792146),(128922058690315,128999547887837)⟩⟩
private theorem minor310Cell19Weight24Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (548007431/10000000000 : ℝ)≤minorWeight p (139141/150000 : ℝ) (139141/150000 : ℝ) (211541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (139141/150000:ℚ))
    (RatInterval.point_contains (139141/150000:ℚ)) (RatInterval.point_contains (211541/150000:ℚ))
  have h0 : (((548007431/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight24Corner0.range
    (RatInterval.point (139141/150000:ℚ)) (RatInterval.point (139141/150000:ℚ))
    (RatInterval.point (211541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight24Corner1 : MinorBoxPowers := ⟨⟨(7874392867428,7876760186540),(7874392867428,7876760186540)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(13715150402788,13729895859144),(13715150402788,13729895859144)⟩,⟨(249557651106320,249746414192549),(250083788494589,250273073426376)⟩⟩
private theorem minor310Cell19Weight24Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (548007431/10000000000 : ℝ)≤minorWeight p (139141/150000 : ℝ) (211541/150000 : ℝ) (211541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (139141/150000:ℚ))
    (RatInterval.point_contains (211541/150000:ℚ)) (RatInterval.point_contains (211541/150000:ℚ))
  have h0 : (((548007431/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight24Corner1.range
    (RatInterval.point (139141/150000:ℚ)) (RatInterval.point (211541/150000:ℚ))
    (RatInterval.point (211541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight24Corner2 : MinorBoxPowers := ⟨⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(7874392867428,7876760186540),(7874392867428,7876760186540)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(13715150402788,13729895859144),(13715150402788,13729895859144)⟩,⟨(249557651106320,249746414192549),(250083788494589,250273073426376)⟩⟩
private theorem minor310Cell19Weight24Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (548007431/10000000000 : ℝ)≤minorWeight p (211541/150000 : ℝ) (139141/150000 : ℝ) (211541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (211541/150000:ℚ))
    (RatInterval.point_contains (139141/150000:ℚ)) (RatInterval.point_contains (211541/150000:ℚ))
  have h0 : (((548007431/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight24Corner2.range
    (RatInterval.point (211541/150000:ℚ)) (RatInterval.point (139141/150000:ℚ))
    (RatInterval.point (211541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight24Corner3 : MinorBoxPowers := ⟨⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(29798010005894,29839014454088),(29798010005894,29839014454088)⟩,⟨(22447157170518,22508977848345),(22447157170518,22508977848345)⟩,⟨(400946700088644,401294688268069),(401876887835846,402225902402544)⟩⟩
private theorem minor310Cell19Weight24Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (548007431/10000000000 : ℝ)≤minorWeight p (211541/150000 : ℝ) (211541/150000 : ℝ) (211541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (211541/150000:ℚ))
    (RatInterval.point_contains (211541/150000:ℚ)) (RatInterval.point_contains (211541/150000:ℚ))
  have h0 : (((548007431/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight24Corner3.range
    (RatInterval.point (211541/150000:ℚ)) (RatInterval.point (211541/150000:ℚ))
    (RatInterval.point (211541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight24 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(139141/150000:ℚ), (211541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(139141/150000:ℚ), (211541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(139141/150000:ℚ), (211541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (548007431/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(139141/150000:ℚ), (211541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight24Corner0Sound p hp) (minor310Cell19Weight24Corner1Sound p hp) (minor310Cell19Weight24Corner2Sound p hp) (minor310Cell19Weight24Corner3Sound p hp)


private def minor310Cell19Weight25Corner0 : MinorBoxPowers := ⟨⟨(3565942952728,3570571168077),(3565942952728,3570571168077)⟩,⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(6102314133675,6112539765747),(6102314133675,6112539765747)⟩,⟨(44101178889558,44116562127233),(44138020844431,44153425598676)⟩⟩
private theorem minor310Cell19Weight25Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (238696061/2000000000 : ℝ)≤minorWeight p (36153/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36153/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((238696061/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight25Corner0.range
    (RatInterval.point (36153/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight25Corner1 : MinorBoxPowers := ⟨⟨(3565942952728,3570571168077),(3565942952728,3570571168077)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(7550730765842,7557925065325),(7550730765842,7557925065325)⟩,⟨(63190230367493,63217615771925),(63239070160096,63266488218790)⟩⟩
private theorem minor310Cell19Weight25Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (238696061/2000000000 : ℝ)≤minorWeight p (36153/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36153/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((238696061/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight25Corner1.range
    (RatInterval.point (36153/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight25Corner2 : MinorBoxPowers := ⟨⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(8307053095024,8312277766532),(8307053095024,8312277766532)⟩,⟨(59256583952309,59281369091713),(59289200515406,59314006968350)⟩⟩
private theorem minor310Cell19Weight25Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (238696061/2000000000 : ℝ)≤minorWeight p (46953/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (46953/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((238696061/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight25Corner2.range
    (RatInterval.point (46953/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight25Corner3 : MinorBoxPowers := ⟨⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(10277818204740,10278776215725),(10277818204740,10278776215725)⟩,⟨(80531133497086,80570625902330),(80574921600333,80614445778438)⟩⟩
private theorem minor310Cell19Weight25Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (238696061/2000000000 : ℝ)≤minorWeight p (46953/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (46953/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((238696061/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight25Corner3.range
    (RatInterval.point (46953/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight25 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36153/50000:ℚ), (46953/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (238696061/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight25Corner0Sound p hp) (minor310Cell19Weight25Corner1Sound p hp) (minor310Cell19Weight25Corner2Sound p hp) (minor310Cell19Weight25Corner3Sound p hp)


private def minor310Cell19Weight26Corner0 : MinorBoxPowers := ⟨⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(8004564083529,8010605689418),(8004564083529,8010605689418)⟩,⟨(40713267643037,40726704010687),(40736085575881,40749534840095)⟩⟩
private theorem minor310Cell19Weight26Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1519197547/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (46953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46953/50000:ℚ))
  have h0 : (((1519197547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight26Corner1 : MinorBoxPowers := ⟨⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(9904489832656,9904812050099),(9904489832656,9904812050099)⟩,⟨(59256583952309,59281369091713),(59289200515406,59314006968350)⟩⟩
private theorem minor310Cell19Weight26Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1519197547/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (46953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46953/50000:ℚ))
  have h0 : (((1519197547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight26Corner2 : MinorBoxPowers := ⟨⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(7408864081962,7411659549239),(7408864081962,7411659549239)⟩,⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(9904489832656,9904812050099),(9904489832656,9904812050099)⟩,⟨(59256583952309,59281369091713),(59289200515406,59314006968350)⟩⟩
private theorem minor310Cell19Weight26Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1519197547/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (46953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46953/50000:ℚ))
  have h0 : (((1519197547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight26Corner3 : MinorBoxPowers := ⟨⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(13148207746004,13152740856282),(13148207746004,13152740856282)⟩,⟨(8187754775615,8189814284528),(8187754775615,8189814284528)⟩,⟨(12246926830685,12255373037375),(12246926830685,12255373037375)⟩,⟨(80531133497086,80570625902330),(80574921600333,80614445778438)⟩⟩
private theorem minor310Cell19Weight26Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1519197547/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (46953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46953/50000:ℚ))
  have h0 : (((1519197547/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight26 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36153/50000:ℚ), (46953/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1519197547/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36153/50000:ℚ), (46953/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight26Corner0Sound p hp) (minor310Cell19Weight26Corner1Sound p hp) (minor310Cell19Weight26Corner2Sound p hp) (minor310Cell19Weight26Corner3Sound p hp)


private theorem minor310Cell19Weight27First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (18347/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (18347/50000 : ℝ)
  have h2 : (⟨(18347/50000:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18347/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (414146408839/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(66986413848747/10000000000000:ℚ), (16786765453607/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) (right:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66986413848747/10000000000000:ℚ), (67561208223267/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39388011343063/5000000000000:ℚ), (2491319553233/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(412488913113/10000000000000:ℚ), (414146408839/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) (right:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1722553701159/10000000000000:ℚ), (432782997237/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38522445348589/5000000000000:ℚ), (77999672002297/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38522445348589/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight27Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18347/50000 : ℝ)^p+(91/50 : ℝ)^p) (18347/50000 : ℝ) := by
  let v0 : ℝ := (18347/50000 : ℝ)
  have h0 : (⟨(18347/50000:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18347/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(412488913113/10000000000000:ℚ), (414146408839/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) (right:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(66986413848747/10000000000000:ℚ), (16786765453607/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) (right:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3369945138093/500000000000:ℚ), (67561208223267/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79261109647947/10000000000000:ℚ), (2491319553233/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1722553701159/10000000000000:ℚ), (432782997237/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(77529977658999/10000000000000:ℚ), (77999672002297/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (77529977658999/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight27Data : MinorBoxPowers := ⟨⟨(412488913113,414146408839),(412488913113,414146408839)⟩,⟨(412488913113,414146408839),(412488913113,414146408839)⟩,⟨(66986413848747,67147061814428),(66986413848747,67147061814428)⟩,⟨(938521732489,946079371583),(938521732489,946079371583)⟩,⟨(251686629894609,251877506195804),(252712986616104,252904883190251)⟩⟩

private theorem minor310Cell19Weight27 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(37589577/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight27First p hp y hy)
  have boundY : minorWeight p (18347/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (18347/50000 : ℝ) (18347/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (18347/50000 : ℝ) y,minorWeight_swap p (18347/50000 : ℝ) (18347/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18347/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (18347/50000:ℚ)) (RatInterval.point_contains (18347/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell19Weight27Data.range (RatInterval.point (18347/50000:ℚ)) (RatInterval.point (18347/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((37589577/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight28First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (18347/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (18347/50000 : ℝ)
  have h2 : (⟨(18347/50000:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18347/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(66986413848747/10000000000000:ℚ), (29801056327103/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) (right:=powerIntervalFromScaled (109/50:ℚ) (118833208621114,119204225308412)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(66986413848747/10000000000000:ℚ), (59602112654207/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39388011343063/5000000000000:ℚ), (140660985863929/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(412488913113/10000000000000:ℚ), (414146408839/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) (right:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1722553701159/10000000000000:ℚ), (432782997237/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(38522445348589/5000000000000:ℚ), (13893843216277/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (38522445348589/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight28Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18347/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (18347/50000 : ℝ)
  have h0 : (⟨(18347/50000:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18347/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(412488913113/10000000000000:ℚ), (414146408839/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) (right:=powerIntervalFromScaled (18347/50000:ℚ) (412488913113,414146408839)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(412488913113/10000000000000:ℚ), (414146408841/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(24254348091/500000000000:ℚ), (488692762433/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(66986413848747/10000000000000:ℚ), (16786765453607/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) (right:=powerIntervalFromScaled (91/50:ℚ) (66986413848747,67147061814428)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(279735264232367/10000000000000:ℚ), (28067471838431/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-28018963142249/1000000000000:ℚ), (-139623285734967/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-139623285734967/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight28Data : MinorBoxPowers := ⟨⟨(412488913113,414146408839),(412488913113,414146408839)⟩,⟨(66986413848747,67147061814428),(66986413848747,67147061814428)⟩,⟨(0,2),(0,2)⟩,⟨(6210211693416,6220248552772),(6210211693416,6220248552772)⟩,⟨(249112094493849,249300415862027),(250123834132669,250313158794104)⟩⟩

private theorem minor310Cell19Weight28 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(249696771/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18347/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight28First p hp y hy)
  have boundY : minorWeight p (18347/50000 : ℝ) y (0 : ℝ)≤minorWeight p (18347/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (18347/50000 : ℝ) y,minorWeight_swap p (18347/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(18347/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (18347/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight28Data.range (RatInterval.point (18347/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((249696771/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight29Corner0 : MinorBoxPowers := ⟨⟨(6682351702432,6685740935203),(6682351702432,6685740935203)⟩,⟨(6682351702432,6685740935203),(6682351702432,6685740935203)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(7414354361757,7421877265814),(7414354361757,7421877265814)⟩,⟨(132834272974166,132915047476207),(133107188103157,133188192807924)⟩⟩
private theorem minor310Cell19Weight29Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (47160479/1000000000 : ℝ)≤minorWeight p (44047/50000 : ℝ) (44047/50000 : ℝ) (72847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (44047/50000:ℚ))
    (RatInterval.point_contains (44047/50000:ℚ)) (RatInterval.point_contains (72847/50000:ℚ))
  have h0 : (((47160479/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight29Corner0.range
    (RatInterval.point (44047/50000:ℚ)) (RatInterval.point (44047/50000:ℚ))
    (RatInterval.point (72847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight29Corner1 : MinorBoxPowers := ⟨⟨(6682351702432,6685740935203),(6682351702432,6685740935203)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(13411096405024,13424491257937),(13411096405024,13424491257937)⟩,⟨(283471777386689,283694688674862),(284147902968925,284371505158132)⟩⟩
private theorem minor310Cell19Weight29Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (47160479/1000000000 : ℝ)≤minorWeight p (44047/50000 : ℝ) (72847/50000 : ℝ) (72847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (44047/50000:ℚ))
    (RatInterval.point_contains (72847/50000:ℚ)) (RatInterval.point_contains (72847/50000:ℚ))
  have h0 : (((47160479/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight29Corner1.range
    (RatInterval.point (44047/50000:ℚ)) (RatInterval.point (72847/50000:ℚ))
    (RatInterval.point (72847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight29Corner2 : MinorBoxPowers := ⟨⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(6682351702432,6685740935203),(6682351702432,6685740935203)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(13411096405024,13424491257937),(13411096405024,13424491257937)⟩,⟨(283471777386689,283694688674862),(284147902968925,284371505158132)⟩⟩
private theorem minor310Cell19Weight29Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (47160479/1000000000 : ℝ)≤minorWeight p (72847/50000 : ℝ) (44047/50000 : ℝ) (72847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72847/50000:ℚ))
    (RatInterval.point_contains (44047/50000:ℚ)) (RatInterval.point_contains (72847/50000:ℚ))
  have h0 : (((47160479/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight29Corner2.range
    (RatInterval.point (72847/50000:ℚ)) (RatInterval.point (44047/50000:ℚ))
    (RatInterval.point (72847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight29Corner3 : MinorBoxPowers := ⟨⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(33043857010208,33093637151114),(33043857010208,33093637151114)⟩,⟨(24233425094934,24306494772347),(24233425094934,24306494772347)⟩,⟨(477260196324506,477693979133440),(478472412988289,478907583107403)⟩⟩
private theorem minor310Cell19Weight29Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (47160479/1000000000 : ℝ)≤minorWeight p (72847/50000 : ℝ) (72847/50000 : ℝ) (72847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72847/50000:ℚ))
    (RatInterval.point_contains (72847/50000:ℚ)) (RatInterval.point_contains (72847/50000:ℚ))
  have h0 : (((47160479/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight29Corner3.range
    (RatInterval.point (72847/50000:ℚ)) (RatInterval.point (72847/50000:ℚ))
    (RatInterval.point (72847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight29 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(44047/50000:ℚ), (72847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44047/50000:ℚ), (72847/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44047/50000:ℚ), (72847/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (47160479/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(44047/50000:ℚ), (72847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight29Corner0Sound p hp) (minor310Cell19Weight29Corner1Sound p hp) (minor310Cell19Weight29Corner2Sound p hp) (minor310Cell19Weight29Corner3Sound p hp)


private def minor310Cell19Weight30Corner0 : MinorBoxPowers := ⟨⟨(3311068473976,3315675160994),(3311068473976,3315675160994)⟩,⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(5821382823098,5832069376706),(5821382823098,5832069376706)⟩,⟨(43938068468062,43953356532445),(43978713948304,43994025715616)⟩⟩
private theorem minor310Cell19Weight30Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (560774877/5000000000 : ℝ)≤minorWeight p (105959/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105959/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((560774877/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight30Corner0.range
    (RatInterval.point (105959/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight30Corner1 : MinorBoxPowers := ⟨⟨(3311068473976,3315675160994),(3311068473976,3315675160994)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(7465217517589,7472618848400),(7465217517589,7472618848400)⟩,⟨(66475274405337,66504875633169),(66531986053454,66561625875163)⟩⟩
private theorem minor310Cell19Weight30Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (560774877/5000000000 : ℝ)≤minorWeight p (105959/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105959/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((560774877/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight30Corner1.range
    (RatInterval.point (105959/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight30Corner2 : MinorBoxPowers := ⟨⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(8316583498987,8321781819339),(8316583498987,8321781819339)⟩,⟨(61613211522705,61639547343418),(61649119173457,61675478787776)⟩⟩
private theorem minor310Cell19Weight30Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (560774877/5000000000 : ℝ)≤minorWeight p (143359/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (143359/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((560774877/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight30Corner2.range
    (RatInterval.point (143359/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight30Corner3 : MinorBoxPowers := ⟨⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(10662682430327,10665009794031),(10662682430327,10665009794031)⟩,⟨(87080491634748,87124796873301),(87131436358099,87175779499511)⟩⟩
private theorem minor310Cell19Weight30Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (560774877/5000000000 : ℝ)≤minorWeight p (143359/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (143359/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((560774877/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight30Corner3.range
    (RatInterval.point (143359/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight30 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105959/150000:ℚ), (143359/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (560774877/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight30Corner0Sound p hp) (minor310Cell19Weight30Corner1Sound p hp) (minor310Cell19Weight30Corner2Sound p hp) (minor310Cell19Weight30Corner3Sound p hp)


private def minor310Cell19Weight31Corner0 : MinorBoxPowers := ⟨⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(7696661086788,7703494539538),(7696661086788,7703494539538)⟩,⟨(39847046971011,39859995995323),(39870127613889,39883089566573)⟩⟩
private theorem minor310Cell19Weight31Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1450748861/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (143359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143359/150000:ℚ))
  have h0 : (((1450748861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight31Corner1 : MinorBoxPowers := ⟨⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(9870034477729,9870472173158),(9870034477729,9870472173158)⟩,⟨(61613211522705,61639547343418),(61649119173457,61675478787776)⟩⟩
private theorem minor310Cell19Weight31Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1450748861/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (143359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143359/150000:ℚ))
  have h0 : (((1450748861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight31Corner2 : MinorBoxPowers := ⟨⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(7027441715184,7030560667425),(7027441715184,7030560667425)⟩,⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(9870034477729,9870472173158),(9870034477729,9870472173158)⟩,⟨(61613211522705,61639547343418),(61649119173457,61675478787776)⟩⟩
private theorem minor310Cell19Weight31Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1450748861/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (143359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143359/150000:ℚ))
  have h0 : (((1450748861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight31Corner3 : MinorBoxPowers := ⟨⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(13731519405744,13737004613638),(13731519405744,13737004613638)⟩,⟨(8658869179481,8660437730925),(8658869179481,8660437730925)⟩,⟨(12647016288649,12657122288884),(12647016288649,12657122288884)⟩,⟨(87080491634748,87124796873301),(87131436358099,87175779499511)⟩⟩
private theorem minor310Cell19Weight31Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1450748861/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (143359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143359/150000:ℚ))
  have h0 : (((1450748861/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight31 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105959/150000:ℚ), (143359/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1450748861/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105959/150000:ℚ), (143359/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight31Corner0Sound p hp) (minor310Cell19Weight31Corner1Sound p hp) (minor310Cell19Weight31Corner2Sound p hp) (minor310Cell19Weight31Corner3Sound p hp)


private theorem minor310Cell19Weight32First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (59791/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (59791/150000 : ℝ)
  have h2 : (⟨(59791/150000:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59791/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (269339171851/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(63542050647101/10000000000000:ℚ), (63690203791911/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) (right:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63542050647101/10000000000000:ℚ), (64228882135613/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7472545156099/1000000000000:ℚ), (9473760115003/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(107340024481/2000000000000:ℚ), (269339171851/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) (right:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2241259711163/10000000000000:ℚ), (90067019067/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14494755216863/2000000000000:ℚ), (73548821208861/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14494755216863/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight32Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((59791/150000 : ℝ)^p+(179/100 : ℝ)^p) (59791/150000 : ℝ) := by
  let v0 : ℝ := (59791/150000 : ℝ)
  have h0 : (⟨(59791/150000:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59791/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(107340024481/2000000000000:ℚ), (269339171851/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) (right:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(63542050647101/10000000000000:ℚ), (63690203791911/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) (right:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32039375384753/5000000000000:ℚ), (64228882135613/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75356610904939/10000000000000:ℚ), (9473760115003/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2241259711163/10000000000000:ℚ), (90067019067/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(9138116928533/1250000000000:ℚ), (73548821208861/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (9138116928533/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight32Data : MinorBoxPowers := ⟨⟨(536700122405,538678343702),(536700122405,538678343702)⟩,⟨(536700122405,538678343702),(536700122405,538678343702)⟩,⟨(63542050647101,63690203791911),(63542050647101,63690203791911)⟩,⟨(1140998718916,1149425427522),(1140998718916,1149425427522)⟩,⟨(232021944526904,232193467755424),(232943104130947,233115525417242)⟩⟩

private theorem minor310Cell19Weight32 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(24769757/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight32First p hp y hy)
  have boundY : minorWeight p (59791/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (59791/150000 : ℝ) (59791/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (59791/150000 : ℝ) y,minorWeight_swap p (59791/150000 : ℝ) (59791/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(59791/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (59791/150000:ℚ)) (RatInterval.point_contains (59791/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell19Weight32Data.range (RatInterval.point (59791/150000:ℚ)) (RatInterval.point (59791/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((24769757/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight33First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (59791/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (59791/150000 : ℝ)
  have h2 : (⟨(59791/150000:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59791/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(63542050647101/10000000000000:ℚ), (15562431159023/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) (right:=powerIntervalFromScaled (221/100:ℚ) (124105166403653,124499449272184)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(63542050647101/10000000000000:ℚ), (62249724636093/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7472545156099/1000000000000:ℚ), (7345467507059/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(107340024481/2000000000000:ℚ), (269339171851/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) (right:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2241259711163/10000000000000:ℚ), (90067019067/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14494755216863/2000000000000:ℚ), (144668090430017/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14494755216863/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight33Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((59791/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (59791/150000 : ℝ)
  have h0 : (⟨(59791/150000:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59791/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(107340024481/2000000000000:ℚ), (269339171851/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) (right:=powerIntervalFromScaled (59791/150000:ℚ) (536700122405,538678343702)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(107340024481/2000000000000:ℚ), (67334792963/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(157789835987/2500000000000:ℚ), (635640445571/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(63542050647101/10000000000000:ℚ), (63690203791911/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) (right:=powerIntervalFromScaled (179/100:ℚ) (63542050647101,63690203791911)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(265351603502293/10000000000000:ℚ), (66556262962547/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-414990457041/15625000000:ℚ), (-132357981528361/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-132357981528361/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight33Data : MinorBoxPowers := ⟨⟨(536700122405,538678343702),(536700122405,538678343702)⟩,⟨(63542050647101,63690203791911),(63542050647101,63690203791911)⟩,⟨(0,2),(0,2)⟩,⟨(6714430068427,6723502405672),(6714430068427,6723502405672)⟩,⟨(228783612306443,228951985268790),(229687607806291,229856859101630)⟩⟩

private theorem minor310Cell19Weight33 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(14694021/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (59791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight33First p hp y hy)
  have boundY : minorWeight p (59791/150000 : ℝ) y (0 : ℝ)≤minorWeight p (59791/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (59791/150000 : ℝ) y,minorWeight_swap p (59791/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(59791/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (59791/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight33Data.range (RatInterval.point (59791/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((14694021/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight34Corner0 : MinorBoxPowers := ⟨⟨(5620314149431,5624389099105),(5620314149431,5624389099105)⟩,⟨(5620314149431,5624389099105),(5620314149431,5624389099105)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(6520602624090,6530061440584),(6520602624090,6530061440584)⟩,⟨(139440328488610,139526711588760),(139773962328128,139860630669174)⟩⟩
private theorem minor310Cell19Weight34Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (20122873/500000000 : ℝ)≤minorWeight p (125141/150000 : ℝ) (125141/150000 : ℝ) (225541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (125141/150000:ℚ))
    (RatInterval.point_contains (125141/150000:ℚ)) (RatInterval.point_contains (225541/150000:ℚ))
  have h0 : (((20122873/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight34Corner0.range
    (RatInterval.point (125141/150000:ℚ)) (RatInterval.point (125141/150000:ℚ))
    (RatInterval.point (225541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight34Corner1 : MinorBoxPowers := ⟨⟨(5620314149431,5624389099105),(5620314149431,5624389099105)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(13054748305409,13066590281484),(13054748305409,13066590281484)⟩,⟨(323256205975268,323520388041660),(324110773721149,324375855461199)⟩⟩
private theorem minor310Cell19Weight34Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (20122873/500000000 : ℝ)≤minorWeight p (125141/150000 : ℝ) (225541/150000 : ℝ) (225541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (125141/150000:ℚ))
    (RatInterval.point_contains (225541/150000:ℚ)) (RatInterval.point_contains (225541/150000:ℚ))
  have h0 : (((20122873/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight34Corner1.range
    (RatInterval.point (125141/150000:ℚ)) (RatInterval.point (225541/150000:ℚ))
    (RatInterval.point (225541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight34Corner2 : MinorBoxPowers := ⟨⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(5620314149431,5624389099105),(5620314149431,5624389099105)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(13054748305409,13066590281484),(13054748305409,13066590281484)⟩,⟨(323256205975268,323520388041660),(324110773721149,324375855461199)⟩⟩
private theorem minor310Cell19Weight34Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (20122873/500000000 : ℝ)≤minorWeight p (225541/150000 : ℝ) (125141/150000 : ℝ) (225541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (225541/150000:ℚ))
    (RatInterval.point_contains (125141/150000:ℚ)) (RatInterval.point_contains (225541/150000:ℚ))
  have h0 : (((20122873/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight34Corner2.range
    (RatInterval.point (225541/150000:ℚ)) (RatInterval.point (125141/150000:ℚ))
    (RatInterval.point (225541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight34Corner3 : MinorBoxPowers := ⟨⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(36524001718391,36583638043818),(36524001718391,36583638043818)⟩,⟨(26098751882862,26184049454775),(26098751882862,26184049454775)⟩,⟨(564986252623153,565522197015916),(566541676726440,567079463006138)⟩⟩
private theorem minor310Cell19Weight34Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (20122873/500000000 : ℝ)≤minorWeight p (225541/150000 : ℝ) (225541/150000 : ℝ) (225541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (225541/150000:ℚ))
    (RatInterval.point_contains (225541/150000:ℚ)) (RatInterval.point_contains (225541/150000:ℚ))
  have h0 : (((20122873/500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight34Corner3.range
    (RatInterval.point (225541/150000:ℚ)) (RatInterval.point (225541/150000:ℚ))
    (RatInterval.point (225541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight34 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(125141/150000:ℚ), (225541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(125141/150000:ℚ), (225541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(125141/150000:ℚ), (225541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (20122873/500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(125141/150000:ℚ), (225541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight34Corner0Sound p hp) (minor310Cell19Weight34Corner1Sound p hp) (minor310Cell19Weight34Corner2Sound p hp) (minor310Cell19Weight34Corner3Sound p hp)


private def minor310Cell19Weight35Corner0 : MinorBoxPowers := ⟨⟨(3068971921278,3073535310626),(3068971921278,3073535310626)⟩,⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(5547897562095,5558988745505),(5547897562095,5558988745505)⟩,⟨(43910276506517,43925548368753),(43954779536115,43970077344700)⟩⟩
private theorem minor310Cell19Weight35Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1051920191/10000000000 : ℝ)≤minorWeight p (103459/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (103459/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1051920191/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight35Corner0.range
    (RatInterval.point (103459/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight35Corner1 : MinorBoxPowers := ⟨⟨(3068971921278,3073535310626),(3068971921278,3073535310626)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(7374220969500,7381838968034),(7374220969500,7381838968034)⟩,⟨(70005113281578,70037137971409),(70070405820672,70102475739022)⟩⟩
private theorem minor310Cell19Weight35Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1051920191/10000000000 : ℝ)≤minorWeight p (103459/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (103459/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1051920191/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight35Corner1.range
    (RatInterval.point (103459/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight35Corner2 : MinorBoxPowers := ⟨⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(8320378457824,8325566274998),(8320378457824,8325566274998)⟩,⟨(64184338285281,64212390088964),(64223563008878,64251641181446)⟩⟩
private theorem minor310Cell19Weight35Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1051920191/10000000000 : ℝ)≤minorWeight p (145859/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145859/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1051920191/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight35Corner2.range
    (RatInterval.point (145859/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight35Corner3 : MinorBoxPowers := ⟨⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(11055606041551,11059380352853),(11055606041551,11059380352853)⟩,⟨(94059553400851,94109114668014),(94118336044971,94167942112590)⟩⟩
private theorem minor310Cell19Weight35Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1051920191/10000000000 : ℝ)≤minorWeight p (145859/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145859/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((1051920191/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight35Corner3.range
    (RatInterval.point (145859/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight35 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(103459/150000:ℚ), (145859/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1051920191/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight35Corner0Sound p hp) (minor310Cell19Weight35Corner1Sound p hp) (minor310Cell19Weight35Corner2Sound p hp) (minor310Cell19Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell19Weight36Corner0 : MinorBoxPowers := ⟨⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(7395696938140,7403264141843),(7395696938140,7403264141843)⟩,⟨(39122193566739,39134738181480),(39145191879533,39157749277266)⟩⟩
private theorem minor310Cell19Weight36Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (86643847/625000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (145859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145859/150000:ℚ))
  have h0 : (((86643847/625000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight36Corner1 : MinorBoxPowers := ⟨⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(9830301088816,9830871447094),(9830301088816,9830871447094)⟩,⟨(64184338285281,64212390088964),(64223563008878,64251641181446)⟩⟩
private theorem minor310Cell19Weight36Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (86643847/625000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (145859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145859/150000:ℚ))
  have h0 : (((86643847/625000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight36Corner2 : MinorBoxPowers := ⟨⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(6659703550285,6663109750498),(6659703550285,6663109750498)⟩,⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(9830301088816,9830871447094),(9830301088816,9830871447094)⟩,⟨(64184338285281,64212390088964),(64223563008878,64251641181446)⟩⟩
private theorem minor310Cell19Weight36Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (86643847/625000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (145859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145859/150000:ℚ))
  have h0 : (((86643847/625000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight36Corner3 : MinorBoxPowers := ⟨⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(14332318146504,14338816670425),(14332318146504,14338816670425)⟩,⟨(9148238389312,9149262862473),(9148238389312,9149262862473)⟩,⟨(13054516434588,13066357410947),(13054516434588,13066357410947)⟩,⟨(94059553400851,94109114668014),(94118336044971,94167942112590)⟩⟩
private theorem minor310Cell19Weight36Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (86643847/625000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (145859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145859/150000:ℚ))
  have h0 : (((86643847/625000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight36 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(103459/150000:ℚ), (145859/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (86643847/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(103459/150000:ℚ), (145859/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight36Corner0Sound p hp) (minor310Cell19Weight36Corner1Sound p hp) (minor310Cell19Weight36Corner2Sound p hp) (minor310Cell19Weight36Corner3Sound p hp)


private theorem minor310Cell19Weight37First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (64541/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (64541/150000 : ℝ)
  have h2 : (⟨(64541/150000:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64541/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (686708325897/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15055259361997/2500000000000:ℚ), (7544670832967/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) (right:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15055259361997/2500000000000:ℚ), (61044074989633/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70819940038833/10000000000000:ℚ), (72032008487767/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(684395729071/10000000000000:ℚ), (686708325897/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) (right:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(14290182823/50000000000:ℚ), (11481763209/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(67949499236583/10000000000000:ℚ), (69173971923167/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (67949499236583/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight37Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((64541/150000 : ℝ)^p+(44/25 : ℝ)^p) (64541/150000 : ℝ) := by
  let v0 : ℝ := (64541/150000 : ℝ)
  have h0 : (⟨(64541/150000:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64541/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(684395729071/10000000000000:ℚ), (686708325897/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) (right:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15055259361997/2500000000000:ℚ), (7544670832967/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) (right:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60905433177059/10000000000000:ℚ), (61044074989633/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71624789416221/10000000000000:ℚ), (72032008487767/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(14290182823/50000000000:ℚ), (11481763209/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(68754348613971/10000000000000:ℚ), (69173971923167/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (68754348613971/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight37Data : MinorBoxPowers := ⟨⟨(684395729071,686708325897),(684395729071,686708325897)⟩,⟨(684395729071,686708325897),(684395729071,686708325897)⟩,⟨(60221037447988,60357366663736),(60221037447988,60357366663736)⟩,⟨(1366585653755,1375836737576),(1366585653755,1375836737576)⟩,⟨(214009000571179,214163139927728),(214834995900977,214989924823342)⟩⟩

private theorem minor310Cell19Weight37 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(64288733/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight37First p hp y hy)
  have boundY : minorWeight p (64541/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (64541/150000 : ℝ) (64541/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (64541/150000 : ℝ) y,minorWeight_swap p (64541/150000 : ℝ) (64541/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(64541/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (64541/150000:ℚ)) (RatInterval.point_contains (64541/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell19Weight37Data.range (RatInterval.point (64541/150000:ℚ)) (RatInterval.point (64541/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((64288733/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight38First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (64541/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (64541/150000 : ℝ)
  have h2 : (⟨(64541/150000:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64541/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15055259361997/2500000000000:ℚ), (64976857360537/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) (right:=powerIntervalFromScaled (56/25:ℚ) (129535172034774,129953714721074)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15055259361997/2500000000000:ℚ), (32488428680269/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70819940038833/10000000000000:ℚ), (15334538337087/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(684395729071/10000000000000:ℚ), (686708325897/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) (right:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(14290182823/50000000000:ℚ), (11481763209/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(67949499236583/10000000000000:ℚ), (15048734680627/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (67949499236583/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight38Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((64541/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (64541/150000 : ℝ)
  have h0 : (⟨(64541/150000:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64541/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(684395729071/10000000000000:ℚ), (686708325897/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) (right:=powerIntervalFromScaled (64541/150000:ℚ) (684395729071,686708325897)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(684395729071/10000000000000:ℚ), (686708325899/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(804849377387/10000000000000:ℚ), (810315824561/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15055259361997/2500000000000:ℚ), (7544670832967/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) (right:=powerIntervalFromScaled (44/25:ℚ) (60221037447988,60357366663736)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(251483052382797/10000000000000:ℚ), (252293792654417/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-25148894327703/1000000000000:ℚ), (-62668184139559/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-62668184139559/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight38Data : MinorBoxPowers := ⟨⟨(684395729071,686708325897),(684395729071,686708325897)⟩,⟨(60221037447988,60357366663736),(60221037447988,60357366663736)⟩,⟨(0,2),(0,2)⟩,⟨(7203165224610,7211180199603),(7203165224610,7211180199603)⟩,⟨(210016843462475,210167177355774),(210823087250950,210974188256148)⟩⟩

private theorem minor310Cell19Weight38 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(171680997/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight38First p hp y hy)
  have boundY : minorWeight p (64541/150000 : ℝ) y (0 : ℝ)≤minorWeight p (64541/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (64541/150000 : ℝ) y,minorWeight_swap p (64541/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(64541/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (64541/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight38Data.range (RatInterval.point (64541/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((171680997/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight39Corner0 : MinorBoxPowers := ⟨⟨(4680193829567,4684665670780),(4680193829567,4684665670780)⟩,⟨(4680193829567,4684665670780),(4680193829567,4684665670780)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(5692330993438,5703214030443),(5692330993438,5703214030443)⟩,⟨(148626520580153,148720824513950),(149028561989539,149123215697831)⟩⟩
private theorem minor310Cell19Weight39Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34092347/1000000000 : ℝ)≤minorWeight p (118141/150000 : ℝ) (118141/150000 : ℝ) (232541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118141/150000:ℚ))
    (RatInterval.point_contains (118141/150000:ℚ)) (RatInterval.point_contains (232541/150000:ℚ))
  have h0 : (((34092347/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight39Corner0.range
    (RatInterval.point (118141/150000:ℚ)) (RatInterval.point (118141/150000:ℚ))
    (RatInterval.point (232541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight39Corner1 : MinorBoxPowers := ⟨⟨(4680193829567,4684665670780),(4680193829567,4684665670780)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(12646780136286,12656885143942),(12646780136286,12656885143942)⟩,⟨(369575327590863,369889005147166),(370641736056024,370956569936529)⟩⟩
private theorem minor310Cell19Weight39Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34092347/1000000000 : ℝ)≤minorWeight p (118141/150000 : ℝ) (232541/150000 : ℝ) (232541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118141/150000:ℚ))
    (RatInterval.point_contains (232541/150000:ℚ)) (RatInterval.point_contains (232541/150000:ℚ))
  have h0 : (((34092347/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight39Corner1.range
    (RatInterval.point (118141/150000:ℚ)) (RatInterval.point (232541/150000:ℚ))
    (RatInterval.point (232541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight39Corner2 : MinorBoxPowers := ⟨⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(4680193829567,4684665670780),(4680193829567,4684665670780)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(12646780136286,12656885143942),(12646780136286,12656885143942)⟩,⟨(369575327590863,369889005147166),(370641736056024,370956569936529)⟩⟩
private theorem minor310Cell19Weight39Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34092347/1000000000 : ℝ)≤minorWeight p (232541/150000 : ℝ) (118141/150000 : ℝ) (232541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (232541/150000:ℚ))
    (RatInterval.point_contains (118141/150000:ℚ)) (RatInterval.point_contains (232541/150000:ℚ))
  have h0 : (((34092347/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight39Corner2.range
    (RatInterval.point (232541/150000:ℚ)) (RatInterval.point (118141/150000:ℚ))
    (RatInterval.point (232541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight39Corner3 : MinorBoxPowers := ⟨⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(40247294051560,40317938666357),(40247294051560,40317938666357)⟩,⟨(28044019909105,28142555612376),(28044019909105,28142555612376)⟩,⟨(665396498139295,666053298024658),(667365832738456,668025040503235)⟩⟩
private theorem minor310Cell19Weight39Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34092347/1000000000 : ℝ)≤minorWeight p (232541/150000 : ℝ) (232541/150000 : ℝ) (232541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (232541/150000:ℚ))
    (RatInterval.point_contains (232541/150000:ℚ)) (RatInterval.point_contains (232541/150000:ℚ))
  have h0 : (((34092347/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight39Corner3.range
    (RatInterval.point (232541/150000:ℚ)) (RatInterval.point (232541/150000:ℚ))
    (RatInterval.point (232541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight39 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118141/150000:ℚ), (232541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(118141/150000:ℚ), (232541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118141/150000:ℚ), (232541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (34092347/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118141/150000:ℚ), (232541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight39Corner0Sound p hp) (minor310Cell19Weight39Corner1Sound p hp) (minor310Cell19Weight39Corner2Sound p hp) (minor310Cell19Weight39Corner3Sound p hp)


private def minor310Cell19Weight40Corner0 : MinorBoxPowers := ⟨⟨(2839298311273,2843798422749),(2839298311273,2843798422749)⟩,⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(5281806279793,5293247353362),(5281806279793,5293247353362)⟩,⟨(44016634510838,44031968399974),(44065079632186,44080441794064)⟩⟩
private theorem minor310Cell19Weight40Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (492405211/5000000000 : ℝ)≤minorWeight p (33653/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (33653/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((492405211/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight40Corner0.range
    (RatInterval.point (33653/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight40Corner1 : MinorBoxPowers := ⟨⟨(2839298311273,2843798422749),(2839298311273,2843798422749)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(7277774222419,7285617719391),(7277774222419,7285617719391)⟩,⟨(73790888055116,73825558410450),(73865532890414,73900255877958)⟩⟩
private theorem minor310Cell19Weight40Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (492405211/5000000000 : ℝ)≤minorWeight p (33653/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (33653/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((492405211/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight40Corner1.range
    (RatInterval.point (33653/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight40Corner2 : MinorBoxPowers := ⟨⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(8318436773513,8323629965352),(8318436773513,8323629965352)⟩,⟨(66979815258171,67009760238872),(67022390051027,67052364079699)⟩⟩
private theorem minor310Cell19Weight40Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (492405211/5000000000 : ℝ)≤minorWeight p (49453/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (49453/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((492405211/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight40Corner2.range
    (RatInterval.point (49453/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight40Corner3 : MinorBoxPowers := ⟨⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(11456631802157,11461932057735),(11456631802157,11461932057735)⟩,⟨(101489866785966,101545157707365),(101557212118963,101612555571409)⟩⟩
private theorem minor310Cell19Weight40Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (492405211/5000000000 : ℝ)≤minorWeight p (49453/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (49453/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((492405211/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight40Corner3.range
    (RatInterval.point (49453/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight40 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(33653/50000:ℚ), (49453/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (492405211/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight40Corner0Sound p hp) (minor310Cell19Weight40Corner1Sound p hp) (minor310Cell19Weight40Corner2Sound p hp) (minor310Cell19Weight40Corner3Sound p hp)


private def minor310Cell19Weight41Corner0 : MinorBoxPowers := ⟨⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(7101629544019,7109873680005),(7101629544019,7109873680005)⟩,⟨(38535239135523,38547458588646),(38557821434693,38570053359298)⟩⟩
private theorem minor310Cell19Weight41Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (10356021/78125000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (49453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49453/50000:ℚ))
  have h0 : (((10356021/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight41Corner1 : MinorBoxPowers := ⟨⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(9785299515879,9786019471163),(9785299515879,9786019471163)⟩,⟨(66979815258171,67009760238872),(67022390051027,67052364079699)⟩⟩
private theorem minor310Cell19Weight41Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (10356021/78125000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (49453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49453/50000:ℚ))
  have h0 : (((10356021/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight41Corner2 : MinorBoxPowers := ⟨⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(6305379373535,6309038204732),(6305379373535,6309038204732)⟩,⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(9785299515879,9786019471163),(9785299515879,9786019471163)⟩,⟨(66979815258171,67009760238872),(67022390051027,67052364079699)⟩⟩
private theorem minor310Cell19Weight41Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (10356021/78125000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (49453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49453/50000:ℚ))
  have h0 : (((10356021/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight41Corner3 : MinorBoxPowers := ⟨⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(14950883459301,14958458457651),(14950883459301,14958458457651)⟩,⟨(9656238630590,9656663525327),(9656238630590,9656663525327)⟩,⟨(13469462524950,13483114829065),(13469462524950,13483114829065)⟩,⟨(101489866785966,101545157707365),(101557212118963,101612555571409)⟩⟩
private theorem minor310Cell19Weight41Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (10356021/78125000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (49453/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49453/50000:ℚ))
  have h0 : (((10356021/78125000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49453/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight41 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(33653/50000:ℚ), (49453/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (10356021/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(33653/50000:ℚ), (49453/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight41Corner0Sound p hp) (minor310Cell19Weight41Corner1Sound p hp) (minor310Cell19Weight41Corner2Sound p hp) (minor310Cell19Weight41Corner3Sound p hp)


private theorem minor310Cell19Weight42First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (23097/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (23097/50000 : ℝ)
  have h2 : (⟨(23097/50000:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23097/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (430223148951/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11404189341457/2000000000000:ℚ), (57146101463651/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) (right:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11404189341457/2000000000000:ℚ), (58006547761553/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67056633327767/10000000000000:ℚ), (68447726358633/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10722402989/125000000000:ℚ), (430223148951/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) (right:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(716428078113/2000000000000:ℚ), (3596665525231/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7932495975317/1250000000000:ℚ), (16216396492017/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7932495975317/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight42Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((23097/50000 : ℝ)^p+(173/100 : ℝ)^p) (23097/50000 : ℝ) := by
  let v0 : ℝ := (23097/50000 : ℝ)
  have h0 : (⟨(23097/50000:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23097/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(10722402989/125000000000:ℚ), (430223148951/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) (right:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11404189341457/2000000000000:ℚ), (57146101463651/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) (right:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11575747789281/2000000000000:ℚ), (58006547761553/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17016349250243/2500000000000:ℚ), (68447726358633/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(716428078113/2000000000000:ℚ), (3596665525231/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64468731475741/10000000000000:ℚ), (16216396492017/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64468731475741/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight42Data : MinorBoxPowers := ⟨⟨(857792239120,860446297902),(857792239120,860446297902)⟩,⟨(857792239120,860446297902),(857792239120,860446297902)⟩,⟨(57020946707285,57146101463651),(57020946707285,57146101463651)⟩,⟨(1615927772941,1625942790433),(1615927772941,1625942790433)⟩,⟨(197568180591867,197706764206748),(198308231353028,198447508453494)⟩⟩

private theorem minor310Cell19Weight42 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(82297807/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight42First p hp y hy)
  have boundY : minorWeight p (23097/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (23097/50000 : ℝ) (23097/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (23097/50000 : ℝ) y,minorWeight_swap p (23097/50000 : ℝ) (23097/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(23097/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (23097/50000:ℚ)) (RatInterval.point_contains (23097/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell19Weight42Data.range (RatInterval.point (23097/50000:ℚ)) (RatInterval.point (23097/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((82297807/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight43First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (23097/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (23097/50000 : ℝ)
  have h2 : (⟨(23097/50000:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23097/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11404189341457/2000000000000:ℚ), (27113914456861/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) (right:=powerIntervalFromScaled (227/100:ℚ) (135125751548074,135569572284305)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11404189341457/2000000000000:ℚ), (135569572284307/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67056633327767/10000000000000:ℚ), (159972095295483/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10722402989/125000000000:ℚ), (430223148951/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) (right:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(716428078113/2000000000000:ℚ), (3596665525231/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7932495975317/1250000000000:ℚ), (78194977452459/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7932495975317/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight43Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((23097/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (23097/50000 : ℝ)
  have h0 : (⟨(23097/50000:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23097/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10722402989/125000000000:ℚ), (430223148951/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) (right:=powerIntervalFromScaled (23097/50000:ℚ) (857792239120,860446297902)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(10722402989/125000000000:ℚ), (53777893619/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(201752734641/2000000000000:ℚ), (1015326631527/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11404189341457/2000000000000:ℚ), (57146101463651/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) (right:=powerIntervalFromScaled (173/100:ℚ) (57020946707285,57146101463651)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(119059736724811/5000000000000:ℚ), (119435352059031/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-237861940444857/10000000000000:ℚ), (-47420829363619/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-47420829363619/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight43Data : MinorBoxPowers := ⟨⟨(857792239120,860446297902),(857792239120,860446297902)⟩,⟨(57020946707285,57146101463651),(57020946707285,57146101463651)⟩,⟨(0,2),(0,2)⟩,⟨(7675476994078,7682363414180),(7675476994078,7682363414180)⟩,⟨(192730414356122,192864480782376),(193448135836089,193582870636004)⟩⟩

private theorem minor310Cell19Weight43 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(398606699/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23097/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight43First p hp y hy)
  have boundY : minorWeight p (23097/50000 : ℝ) y (0 : ℝ)≤minorWeight p (23097/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (23097/50000 : ℝ) y,minorWeight_swap p (23097/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(23097/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (23097/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight43Data.range (RatInterval.point (23097/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((398606699/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight44Corner0 : MinorBoxPowers := ⟨⟨(3853985447231,3858610468769),(3853985447231,3858610468769)⟩,⟨(3853985447231,3858610468769),(3853985447231,3858610468769)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(4928196055554,4940031434654),(4928196055554,4940031434654)⟩,⟨(160541563918386,160646339566849),(161021801333123,161127003514100)⟩⟩
private theorem minor310Cell19Weight44Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (57376929/2000000000 : ℝ)≤minorWeight p (37047/50000 : ℝ) (37047/50000 : ℝ) (79847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37047/50000:ℚ))
    (RatInterval.point_contains (37047/50000:ℚ)) (RatInterval.point_contains (79847/50000:ℚ))
  have h0 : (((57376929/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight44Corner0.range
    (RatInterval.point (37047/50000:ℚ)) (RatInterval.point (37047/50000:ℚ))
    (RatInterval.point (79847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight44Corner1 : MinorBoxPowers := ⟨⟨(3853985447231,3858610468769),(3853985447231,3858610468769)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(12187994480705,12196199940775),(12187994480705,12196199940775)⟩,⟨(423148338387320,423520960261523),(424465461725580,424839553763902)⟩⟩
private theorem minor310Cell19Weight44Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (57376929/2000000000 : ℝ)≤minorWeight p (37047/50000 : ℝ) (79847/50000 : ℝ) (79847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37047/50000:ℚ))
    (RatInterval.point_contains (79847/50000:ℚ)) (RatInterval.point_contains (79847/50000:ℚ))
  have h0 : (((57376929/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight44Corner1.range
    (RatInterval.point (37047/50000:ℚ)) (RatInterval.point (79847/50000:ℚ))
    (RatInterval.point (79847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight44Corner2 : MinorBoxPowers := ⟨⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(3853985447231,3858610468769),(3853985447231,3858610468769)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(12187994480705,12196199940775),(12187994480705,12196199940775)⟩,⟨(423148338387320,423520960261523),(424465461725580,424839553763902)⟩⟩
private theorem minor310Cell19Weight44Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (57376929/2000000000 : ℝ)≤minorWeight p (79847/50000 : ℝ) (37047/50000 : ℝ) (79847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79847/50000:ℚ))
    (RatInterval.point_contains (37047/50000:ℚ)) (RatInterval.point_contains (79847/50000:ℚ))
  have h0 : (((57376929/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight44Corner2.range
    (RatInterval.point (79847/50000:ℚ)) (RatInterval.point (37047/50000:ℚ))
    (RatInterval.point (79847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight44Corner3 : MinorBoxPowers := ⟨⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(44222632418660,44305510547054),(44222632418660,44305510547054)⟩,⟨(30070093971411,30182908983023),(30070093971411,30182908983023)⟩,⟨(779858835699379,780657741569496),(782323317585183,783125328856171)⟩⟩
private theorem minor310Cell19Weight44Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (57376929/2000000000 : ℝ)≤minorWeight p (79847/50000 : ℝ) (79847/50000 : ℝ) (79847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79847/50000:ℚ))
    (RatInterval.point_contains (79847/50000:ℚ)) (RatInterval.point_contains (79847/50000:ℚ))
  have h0 : (((57376929/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight44Corner3.range
    (RatInterval.point (79847/50000:ℚ)) (RatInterval.point (79847/50000:ℚ))
    (RatInterval.point (79847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight44 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37047/50000:ℚ), (79847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37047/50000:ℚ), (79847/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37047/50000:ℚ), (79847/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (57376929/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37047/50000:ℚ), (79847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight44Corner0Sound p hp) (minor310Cell19Weight44Corner1Sound p hp) (minor310Cell19Weight44Corner2Sound p hp) (minor310Cell19Weight44Corner3Sound p hp)


private def minor310Cell19Weight45Corner0 : MinorBoxPowers := ⟨⟨(2621694201524,2626112802302),(2621694201524,2626112802302)⟩,⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(5023056265305,5034794053036),(5023056265305,5034794053036)⟩,⟨(44256480989250,44271954975991),(44308983093069,44324487787843)⟩⟩
private theorem minor310Cell19Weight45Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184076527/2000000000 : ℝ)≤minorWeight p (98459/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98459/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((184076527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight45Corner0.range
    (RatInterval.point (98459/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight45Corner1 : MinorBoxPowers := ⟨⟨(2621694201524,2626112802302),(2621694201524,2626112802302)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(7175912957749,7183989917875),(7175912957749,7183989917875)⟩,⟨(77844178342929,77881731914288),(77929012488280,77966626944065)⟩⟩
private theorem minor310Cell19Weight45Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184076527/2000000000 : ℝ)≤minorWeight p (98459/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98459/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((184076527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight45Corner1.range
    (RatInterval.point (98459/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight45Corner2 : MinorBoxPowers := ⟨⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(8310759058931,8315973487998),(8310759058931,8315973487998)⟩,⟨(70009209130151,70041236656779),(70056903023057,70088963586767)⟩⟩
private theorem minor310Cell19Weight45Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184076527/2000000000 : ℝ)≤minorWeight p (150859/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (150859/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((184076527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight45Corner2.range
    (RatInterval.point (150859/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight45Corner3 : MinorBoxPowers := ⟨⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(11865802069712,11872708659795),(11865802069712,11872708659795)⟩,⟨(109392695647323,109454220920035),(109471447477403,109533035568015)⟩⟩
private theorem minor310Cell19Weight45Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184076527/2000000000 : ℝ)≤minorWeight p (150859/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (150859/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((184076527/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight45Corner3.range
    (RatInterval.point (150859/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight45 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98459/150000:ℚ), (150859/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (184076527/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight45Corner0Sound p hp) (minor310Cell19Weight45Corner1Sound p hp) (minor310Cell19Weight45Corner2Sound p hp) (minor310Cell19Weight45Corner3Sound p hp)


private def minor310Cell19Weight46Corner0 : MinorBoxPowers := ⟨⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(6814416349075,6823281884300),(6814416349075,6823281884300)⟩,⟨(38082599213895,38094569347239),(38105790132205,38117773008777)⟩⟩
private theorem minor310Cell19Weight46Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (634141537/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (150859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150859/150000:ℚ))
  have h0 : (((634141537/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight46Corner1 : MinorBoxPowers := ⟨⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(9735040978255,9735927179401),(9735040978255,9735927179401)⟩,⟨(70009209130151,70041236656779),(70056903023057,70088963586767)⟩⟩
private theorem minor310Cell19Weight46Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (634141537/5000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (150859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150859/150000:ℚ))
  have h0 : (((634141537/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight46Corner2 : MinorBoxPowers := ⟨⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(5964199799067,5968078241040),(5964199799067,5968078241040)⟩,⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(9735040978255,9735927179401),(9735040978255,9735927179401)⟩,⟨(70009209130151,70041236656779),(70056903023057,70088963586767)⟩⟩
private theorem minor310Cell19Weight46Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (634141537/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (150859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150859/150000:ℚ))
  have h0 : (((634141537/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight46Corner3 : MinorBoxPowers := ⟨⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(15587495494766,15596212085626),(15587495494766,15596212085626)⟩,⟨(10183014695186,10183247291410),(10183014695186,10183247291410)⟩,⟨(13891889511508,13907430657826),(13891889511508,13907430657826)⟩,⟨(109392695647323,109454220920035),(109471447477403,109533035568015)⟩⟩
private theorem minor310Cell19Weight46Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (634141537/5000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (150859/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150859/150000:ℚ))
  have h0 : (((634141537/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150859/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight46 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98459/150000:ℚ), (150859/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (634141537/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98459/150000:ℚ), (150859/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight46Corner0Sound p hp) (minor310Cell19Weight46Corner1Sound p hp) (minor310Cell19Weight46Corner2Sound p hp) (minor310Cell19Weight46Corner3Sound p hp)


private theorem minor310Cell19Weight47First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (74041/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (74041/150000 : ℝ)
  have h2 : (⟨(74041/150000:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74041/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1062131059439/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53939358153197/10000000000000:ℚ), (5405396672839/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) (right:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53939358153197/10000000000000:ℚ), (55116097787829/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63432685188159/10000000000000:ℚ), (65036995389639/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(529567881759/5000000000000:ℚ), (1062131059439/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) (right:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4422950948451/10000000000000:ℚ), (554963478557/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(58992977359703/10000000000000:ℚ), (15153511110297/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (58992977359703/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight47Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((74041/150000 : ℝ)^p+(17/10 : ℝ)^p) (74041/150000 : ℝ) := by
  let v0 : ℝ := (74041/150000 : ℝ)
  have h0 : (⟨(74041/150000:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74041/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(529567881759/5000000000000:ℚ), (1062131059439/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) (right:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(53939358153197/10000000000000:ℚ), (5405396672839/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) (right:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10999698783343/2000000000000:ℚ), (55116097787829/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8084778605757/1250000000000:ℚ), (65036995389639/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4422950948451/10000000000000:ℚ), (554963478557/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(9412268909/1562500000:ℚ), (15153511110297/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (9412268909/1562500000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight47Data : MinorBoxPowers := ⟨⟨(1059135763518,1062131059439),(1059135763518,1062131059439)⟩,⟨(1059135763518,1062131059439),(1059135763518,1062131059439)⟩,⟨(53939358153197,54053966728390),(53939358153197,54053966728390)⟩,⟨(1889640547277,1900343681399),(1889640547277,1900343681399)⟩,⟨(182622059272876,182746780257384),(183284608730122,183409938305446)⟩⟩

private theorem minor310Cell19Weight47 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(4162353/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight47First p hp y hy)
  have boundY : minorWeight p (74041/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (74041/150000 : ℝ) (74041/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (74041/150000 : ℝ) y,minorWeight_swap p (74041/150000 : ℝ) (74041/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(74041/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (74041/150000:ℚ)) (RatInterval.point_contains (74041/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell19Weight47Data.range (RatInterval.point (74041/150000:ℚ)) (RatInterval.point (74041/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((4162353/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell19Weight48First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (74041/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (74041/150000 : ℝ)
  have h2 : (⟨(74041/150000:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74041/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(53939358153197/10000000000000:ℚ), (70674789373837/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) (right:=powerIntervalFromScaled (23/10:ℚ) (140879436938700,141349578747674)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53939358153197/10000000000000:ℚ), (35337394686919/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63432685188159/10000000000000:ℚ), (83396251461129/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(529567881759/5000000000000:ℚ), (1062131059439/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) (right:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4422950948451/10000000000000:ℚ), (554963478557/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(58992977359703/10000000000000:ℚ), (162369551973807/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (58992977359703/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight48Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((74041/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (74041/150000 : ℝ)
  have h0 : (⟨(74041/150000:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74041/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(529567881759/5000000000000:ℚ), (1062131059439/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) (right:=powerIntervalFromScaled (74041/150000:ℚ) (1059135763518,1062131059439)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(529567881759/5000000000000:ℚ), (1062131059441/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1245543657897/10000000000000:ℚ), (1253314650141/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(53939358153197/10000000000000:ℚ), (5405396672839/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) (right:=powerIntervalFromScaled (17/10:ℚ) (53939358153197,54053966728390)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(901003038591/40000000000:ℚ), (225945580924671/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-112350018633387/5000000000000:ℚ), (-223997444997609/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-223997444997609/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight48Data : MinorBoxPowers := ⟨⟨(1059135763518,1062131059439),(1059135763518,1062131059439)⟩,⟨(53939358153197,54053966728390),(53939358153197,54053966728390)⟩,⟨(0,2),(0,2)⟩,⟨(8130538804089,8136244802746),(8130538804089,8136244802746)⟩,⟨(176845356261618,176964795188231),(177483058634917,177603078505269)⟩⟩

private theorem minor310Cell19Weight48 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(230038407/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74041/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight48First p hp y hy)
  have boundY : minorWeight p (74041/150000 : ℝ) y (0 : ℝ)≤minorWeight p (74041/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (74041/150000 : ℝ) y,minorWeight_swap p (74041/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(74041/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (74041/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight48Data.range (RatInterval.point (74041/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((230038407/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight49Corner0 : MinorBoxPowers := ⟨⟨(3133768717143,3138345974472),(3133768717143,3138345974472)⟩,⟨(3133768717143,3138345974472),(3133768717143,3138345974472)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(4226802382599,4239158936887),(4226802382599,4239158936887)⟩,⟨(175374057129379,175492157776742),(175944502528973,176063121704549)⟩⟩
private theorem minor310Cell19Weight49Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (239917781/10000000000 : ℝ)≤minorWeight p (104141/150000 : ℝ) (104141/150000 : ℝ) (246541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (104141/150000:ℚ))
    (RatInterval.point_contains (104141/150000:ℚ)) (RatInterval.point_contains (246541/150000:ℚ))
  have h0 : (((239917781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight49Corner0.range
    (RatInterval.point (104141/150000:ℚ)) (RatInterval.point (104141/150000:ℚ))
    (RatInterval.point (246541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight49Corner1 : MinorBoxPowers := ⟨⟨(3133768717143,3138345974472),(3133768717143,3138345974472)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(11679336554625,11685505034825),(11679336554625,11685505034825)⟩,⟨(484748819395701,485191184006609),(486361576035671,486805792408139)⟩⟩
private theorem minor310Cell19Weight49Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (239917781/10000000000 : ℝ)≤minorWeight p (104141/150000 : ℝ) (246541/150000 : ℝ) (246541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (104141/150000:ℚ))
    (RatInterval.point_contains (246541/150000:ℚ)) (RatInterval.point_contains (246541/150000:ℚ))
  have h0 : (((239917781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight49Corner1.range
    (RatInterval.point (104141/150000:ℚ)) (RatInterval.point (246541/150000:ℚ))
    (RatInterval.point (246541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight49Corner2 : MinorBoxPowers := ⟨⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(3133768717143,3138345974472),(3133768717143,3138345974472)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(11679336554625,11685505034825),(11679336554625,11685505034825)⟩,⟨(484748819395701,485191184006609),(486361576035671,486805792408139)⟩⟩
private theorem minor310Cell19Weight49Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (239917781/10000000000 : ℝ)≤minorWeight p (246541/150000 : ℝ) (104141/150000 : ℝ) (246541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (246541/150000:ℚ))
    (RatInterval.point_contains (104141/150000:ℚ)) (RatInterval.point_contains (246541/150000:ℚ))
  have h0 : (((239917781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight49Corner2.range
    (RatInterval.point (246541/150000:ℚ)) (RatInterval.point (104141/150000:ℚ))
    (RatInterval.point (246541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight49Corner3 : MinorBoxPowers := ⟨⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(48458962509864,48555373970268),(48458962509864,48555373970268)⟩,⟨(32177822154605,32305988205414),(32177822154605,32305988205414)⟩,⟨(909841503039148,910806565149930),(912893975388792,913862994610669)⟩⟩
private theorem minor310Cell19Weight49Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (239917781/10000000000 : ℝ)≤minorWeight p (246541/150000 : ℝ) (246541/150000 : ℝ) (246541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (246541/150000:ℚ))
    (RatInterval.point_contains (246541/150000:ℚ)) (RatInterval.point_contains (246541/150000:ℚ))
  have h0 : (((239917781/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight49Corner3.range
    (RatInterval.point (246541/150000:ℚ)) (RatInterval.point (246541/150000:ℚ))
    (RatInterval.point (246541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight49 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(104141/150000:ℚ), (246541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(104141/150000:ℚ), (246541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(104141/150000:ℚ), (246541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (239917781/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(104141/150000:ℚ), (246541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight49Corner0Sound p hp) (minor310Cell19Weight49Corner1Sound p hp) (minor310Cell19Weight49Corner2Sound p hp) (minor310Cell19Weight49Corner3Sound p hp)


private def minor310Cell19Weight50Corner0 : MinorBoxPowers := ⟨⟨(2415807721748,2420128283916),(2415807721748,2420128283916)⟩,⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(4771594148168,4783577049541),(4771594148168,4783577049541)⟩,⟨(44629647482348,44645340047896),(44686351795618,44702077639563)⟩⟩
private theorem minor310Cell19Weight50Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (171749703/2000000000 : ℝ)≤minorWeight p (95959/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (95959/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((171749703/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight50Corner0.range
    (RatInterval.point (95959/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight50Corner1 : MinorBoxPowers := ⟨⟨(2415807721748,2420128283916),(2415807721748,2420128283916)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(7068675550273,7076993009771),(7068675550273,7076993009771)⟩,⟨(82176995880778,82217686355613),(82272925310893,82313685856093)⟩⟩
private theorem minor310Cell19Weight50Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (171749703/2000000000 : ℝ)≤minorWeight p (95959/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (95959/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((171749703/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight50Corner1.range
    (RatInterval.point (95959/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight50Corner2 : MinorBoxPowers := ⟨⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(8297347739321,8302599207733),(8297347739321,8302599207733)⟩,⟨(73282524012765,73316836392935),(73339123356844,73373475551698)⟩⟩
private theorem minor310Cell19Weight50Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (171749703/2000000000 : ℝ)≤minorWeight p (153359/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (153359/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((171749703/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight50Corner2.range
    (RatInterval.point (153359/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight50Corner3 : MinorBoxPowers := ⟨⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(12283158805122,12291753505393),(12283158805122,12291753505393)⟩,⟨(117789852697583,117858149350963),(117885413406574,117953787949187)⟩⟩
private theorem minor310Cell19Weight50Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (171749703/2000000000 : ℝ)≤minorWeight p (153359/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (153359/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((171749703/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight50Corner3.range
    (RatInterval.point (153359/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight50 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(95959/150000:ℚ), (153359/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (171749703/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight50Corner0Sound p hp) (minor310Cell19Weight50Corner1Sound p hp) (minor310Cell19Weight50Corner2Sound p hp) (minor310Cell19Weight50Corner3Sound p hp)


private def minor310Cell19Weight51Corner0 : MinorBoxPowers := ⟨⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(6534014322969,6543447018569),(6534014322969,6543447018569)⟩,⟨(37761200297887,37772994167864),(37787477024735,37799285281467)⟩⟩
private theorem minor310Cell19Weight51Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (121419009/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (153359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153359/150000:ℚ))
  have h0 : (((121419009/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight51Corner1 : MinorBoxPowers := ⟨⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(9679538086371,9680606861901),(9679538086371,9680606861901)⟩,⟨(73282524012765,73316836392935),(73339123356844,73373475551698)⟩⟩
private theorem minor310Cell19Weight51Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (121419009/1000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (153359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153359/150000:ℚ))
  have h0 : (((121419009/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight51Corner2 : MinorBoxPowers := ⟨⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(5635896280631,5639962886460),(5635896280631,5639962886460)⟩,⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(9679538086371,9680606861901),(9679538086371,9680606861901)⟩,⟨(73282524012765,73316836392935),(73339123356844,73373475551698)⟩⟩
private theorem minor310Cell19Weight51Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (121419009/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (153359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153359/150000:ℚ))
  have h0 : (((121419009/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight51Corner3 : MinorBoxPowers := ⟨⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(16242435055947,16252360336591),(16242435055947,16252360336591)⟩,⟨(10728692461594,10729642906376),(10728692461594,10729642906376)⟩,⟨(14321832047961,14339340707620),(14321832047961,14339340707620)⟩,⟨(117789852697583,117858149350963),(117885413406574,117953787949187)⟩⟩
private theorem minor310Cell19Weight51Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (121419009/1000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (153359/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153359/150000:ℚ))
  have h0 : (((121419009/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153359/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight51 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(95959/150000:ℚ), (153359/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (121419009/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(95959/150000:ℚ), (153359/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight51Corner0Sound p hp) (minor310Cell19Weight51Corner1Sound p hp) (minor310Cell19Weight51Corner2Sound p hp) (minor310Cell19Weight51Corner3Sound p hp)


private theorem minor310Cell19Weight52First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (78791/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (78791/150000 : ℝ)
  have h2 : (⟨(78791/150000:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78791/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1294028622397/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25486929445019/5000000000000:ℚ), (2553926430211/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) (right:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25486929445019/5000000000000:ℚ), (52372557226617/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14986314513671/2500000000000:ℚ), (61799617527409/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1290700338451/10000000000000:ℚ), (1294028622397/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) (right:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5389964613371/10000000000000:ℚ), (270451982081/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6817027301633/1250000000000:ℚ), (28204826457019/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6817027301633/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight52Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((78791/150000 : ℝ)^p+(167/100 : ℝ)^p) (78791/150000 : ℝ) := by
  let v0 : ℝ := (78791/150000 : ℝ)
  have h0 : (⟨(78791/150000:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78791/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1290700338451/10000000000000:ℚ), (1294028622397/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) (right:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(25486929445019/5000000000000:ℚ), (2553926430211/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) (right:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52264559228489/10000000000000:ℚ), (52372557226617/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61463121652703/10000000000000:ℚ), (61799617527409/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5389964613371/10000000000000:ℚ), (270451982081/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(56054082011083/10000000000000:ℚ), (28204826457019/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (56054082011083/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight52Data : MinorBoxPowers := ⟨⟨(1290700338451,1294028622397),(1290700338451,1294028622397)⟩,⟨(1290700338451,1294028622397),(1290700338451,1294028622397)⟩,⟨(50973858890038,51078528604220),(50973858890038,51078528604220)⟩,⟨(2188312968573,2199613372441),(2188312968573,2199613372441)⟩,⟨(169095696209255,169208119057153),(169688447935911,169801404522375)⟩⟩

private theorem minor310Cell19Weight52 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(6504049/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight52First p hp y hy)
  have boundY : minorWeight p (78791/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (78791/150000 : ℝ) (78791/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (78791/150000 : ℝ) y,minorWeight_swap p (78791/150000 : ℝ) (78791/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(78791/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (78791/150000:ℚ)) (RatInterval.point_contains (78791/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell19Weight52Data.range (RatInterval.point (78791/150000:ℚ)) (RatInterval.point (78791/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((6504049/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight53First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (78791/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (78791/150000 : ℝ)
  have h2 : (⟨(78791/150000:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78791/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(25486929445019/5000000000000:ℚ), (73648148493373/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) (right:=powerIntervalFromScaled (233/100:ℚ) (146798766098353,147296296986746)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25486929445019/5000000000000:ℚ), (36824074246687/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14986314513671/2500000000000:ℚ), (173809630444363/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1290700338451/10000000000000:ℚ), (1294028622397/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) (right:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5389964613371/10000000000000:ℚ), (270451982081/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(6817027301633/1250000000000:ℚ), (10526229114437/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (6817027301633/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight53Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((78791/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (78791/150000 : ℝ)
  have h0 : (⟨(78791/150000:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78791/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1290700338451/10000000000000:ℚ), (1294028622397/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) (right:=powerIntervalFromScaled (78791/150000:ℚ) (1290700338451,1294028622397)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1290700338451/10000000000000:ℚ), (1294028622399/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(758931799009/5000000000000:ℚ), (1526953774431/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(25486929445019/5000000000000:ℚ), (2553926430211/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) (right:=powerIntervalFromScaled (167/100:ℚ) (50973858890038,51078528604220)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(106433417362399/5000000000000:ℚ), (5337706239141/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-105995192983811/5000000000000:ℚ), (-211339880950367/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-211339880950367/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight53Data : MinorBoxPowers := ⟨⟨(1290700338451,1294028622397),(1290700338451,1294028622397)⟩,⟨(50973858890038,51078528604220),(50973858890038,51078528604220)⟩,⟨(0,2),(0,2)⟩,⟨(8567619152549,8572110203421),(8567619152549,8572110203421)⟩,⟨(162285152143741,162391478001545),(162850648827336,162957478412073)⟩⟩

private theorem minor310Cell19Weight53 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(264106423/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (78791/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight53First p hp y hy)
  have boundY : minorWeight p (78791/150000 : ℝ) y (0 : ℝ)≤minorWeight p (78791/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (78791/150000 : ℝ) y,minorWeight_swap p (78791/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(78791/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (78791/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight53Data.range (RatInterval.point (78791/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((264106423/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight54Corner0 : MinorBoxPowers := ⟨⟨(2511712740709,2516081608961),(2511712740709,2516081608961)⟩,⟨(2511712740709,2516081608961),(2511712740709,2516081608961)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(3586697034003,3599185273247),(3586697034003,3599185273247)⟩,⟨(193347854223063,193482495598649),(194022897988549,194158168483943)⟩⟩
private theorem minor310Cell19Weight54Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184730679/10000000000 : ℝ)≤minorWeight p (97141/150000 : ℝ) (97141/150000 : ℝ) (253541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97141/150000:ℚ))
    (RatInterval.point_contains (97141/150000:ℚ)) (RatInterval.point_contains (253541/150000:ℚ))
  have h0 : (((184730679/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight54Corner0.range
    (RatInterval.point (97141/150000:ℚ)) (RatInterval.point (97141/150000:ℚ))
    (RatInterval.point (253541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight54Corner1 : MinorBoxPowers := ⟨⟨(2511712740709,2516081608961),(2511712740709,2516081608961)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(11121912214334,11125935447820),(11121912214334,11125935447820)⟩,⟨(555204558227882,555728942635257),(557164515607772,557691213062654)⟩⟩
private theorem minor310Cell19Weight54Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184730679/10000000000 : ℝ)≤minorWeight p (97141/150000 : ℝ) (253541/150000 : ℝ) (253541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97141/150000:ℚ))
    (RatInterval.point_contains (253541/150000:ℚ)) (RatInterval.point_contains (253541/150000:ℚ))
  have h0 : (((184730679/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight54Corner1.range
    (RatInterval.point (97141/150000:ℚ)) (RatInterval.point (253541/150000:ℚ))
    (RatInterval.point (253541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight54Corner2 : MinorBoxPowers := ⟨⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(2511712740709,2516081608961),(2511712740709,2516081608961)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(11121912214334,11125935447820),(11121912214334,11125935447820)⟩,⟨(555204558227882,555728942635257),(557164515607772,557691213062654)⟩⟩
private theorem minor310Cell19Weight54Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184730679/10000000000 : ℝ)≤minorWeight p (253541/150000 : ℝ) (97141/150000 : ℝ) (253541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (253541/150000:ℚ))
    (RatInterval.point_contains (97141/150000:ℚ)) (RatInterval.point_contains (253541/150000:ℚ))
  have h0 : (((184730679/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight54Corner2.range
    (RatInterval.point (253541/150000:ℚ)) (RatInterval.point (97141/150000:ℚ))
    (RatInterval.point (253541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight54Corner3 : MinorBoxPowers := ⟨⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(52965276154497,53076596804353),(52965276154497,53076596804353)⟩,⟨(34368036628421,34512655631474),(34368036628421,34512655631474)⟩,⟨(1056917177316365,1058075502719651),(1060663227319350,1061826541141846)⟩⟩
private theorem minor310Cell19Weight54Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (184730679/10000000000 : ℝ)≤minorWeight p (253541/150000 : ℝ) (253541/150000 : ℝ) (253541/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (253541/150000:ℚ))
    (RatInterval.point_contains (253541/150000:ℚ)) (RatInterval.point_contains (253541/150000:ℚ))
  have h0 : (((184730679/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight54Corner3.range
    (RatInterval.point (253541/150000:ℚ)) (RatInterval.point (253541/150000:ℚ))
    (RatInterval.point (253541/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight54 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97141/150000:ℚ), (253541/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97141/150000:ℚ), (253541/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97141/150000:ℚ), (253541/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (184730679/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97141/150000:ℚ), (253541/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight54Corner0Sound p hp) (minor310Cell19Weight54Corner1Sound p hp) (minor310Cell19Weight54Corner2Sound p hp) (minor310Cell19Weight54Corner3Sound p hp)


private def minor310Cell19Weight55Corner0 : MinorBoxPowers := ⟨⟨(2221288606489,2225496263864),(2221288606489,2225496263864)⟩,⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(4527365877887,4539543879972),(4527365877887,4539543879972)⟩,⟨(45136443565025,45152434155458),(45197525791980,45213552392893)⟩⟩
private theorem minor310Cell19Weight55Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (159995087/2000000000 : ℝ)≤minorWeight p (31153/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31153/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((159995087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight55Corner0.range
    (RatInterval.point (31153/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight55Corner1 : MinorBoxPowers := ⟨⟨(2221288606489,2225496263864),(2221288606489,2225496263864)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(6956103193465,6964667195154),(6956103193465,6964667195154)⟩,⟨(86801778545761,86845876546044),(86909781657712,86953959939214)⟩⟩
private theorem minor310Cell19Weight55Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (159995087/2000000000 : ℝ)≤minorWeight p (31153/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31153/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((159995087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight55Corner1.range
    (RatInterval.point (31153/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight55Corner2 : MinorBoxPowers := ⟨⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(8278207058122,8283511262261),(8278207058122,8283511262261)⟩,⟨(76812867440403,76849682598600),(76879119971550,76915982468788)⟩⟩
private theorem minor310Cell19Weight55Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (159995087/2000000000 : ℝ)≤minorWeight p (51953/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51953/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((159995087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight55Corner2.range
    (RatInterval.point (51953/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight55Corner3 : MinorBoxPowers := ⟨⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(12708743581810,12719109545450),(12708743581810,12719109545450)⟩,⟨(126706984593617,126782625998647),(126821213621326,126896950093663)⟩⟩
private theorem minor310Cell19Weight55Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (159995087/2000000000 : ℝ)≤minorWeight p (51953/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51953/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((159995087/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight55Corner3.range
    (RatInterval.point (51953/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight55 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31153/50000:ℚ), (51953/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (159995087/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight55Corner0Sound p hp) (minor310Cell19Weight55Corner1Sound p hp) (minor310Cell19Weight55Corner2Sound p hp) (minor310Cell19Weight55Corner3Sound p hp)


private def minor310Cell19Weight56Corner0 : MinorBoxPowers := ⟨⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(6260379946539,6270326866573),(6260379946539,6270326866573)⟩,⟨(37570476893282,37582166469457),(37599867537751,37611573170883)⟩⟩
private theorem minor310Cell19Weight56Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1163095289/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (51953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51953/50000:ℚ))
  have h0 : (((1163095289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight56Corner1 : MinorBoxPowers := ⟨⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(9618804866451,9620072189010),(9618804866451,9620072189010)⟩,⟨(76812867440403,76849682598600),(76879119971550,76915982468788)⟩⟩
private theorem minor310Cell19Weight56Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1163095289/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (51953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51953/50000:ℚ))
  have h0 : (((1163095289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight56Corner2 : MinorBoxPowers := ⟨⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(5320201123733,5324425996003),(5320201123733,5324425996003)⟩,⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(9618804866451,9620072189010),(9618804866451,9620072189010)⟩,⟨(76812867440403,76849682598600),(76879119971550,76915982468788)⟩⟩
private theorem minor310Cell19Weight56Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1163095289/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (51953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51953/50000:ℚ))
  have h0 : (((1163095289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight56Corner3 : MinorBoxPowers := ⟨⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(16915983591293,16927186657527),(16915983591293,16927186657527)⟩,⟨(11294074012692,11295805141016),(11294074012692,11295805141016)⟩,⟨(14759324496322,14778880491116),(14759324496322,14778880491116)⟩,⟨(126706984593617,126782625998647),(126821213621326,126896950093663)⟩⟩
private theorem minor310Cell19Weight56Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (1163095289/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (51953/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51953/50000:ℚ))
  have h0 : (((1163095289/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51953/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight56 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31153/50000:ℚ), (51953/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1163095289/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31153/50000:ℚ), (51953/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight56Corner0Sound p hp) (minor310Cell19Weight56Corner1Sound p hp) (minor310Cell19Weight56Corner2Sound p hp) (minor310Cell19Weight56Corner3Sound p hp)


private theorem minor310Cell19Weight57First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27847/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27847/50000 : ℝ)
  have h2 : (⟨(27847/50000:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27847/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1558430760207/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48122043505337/10000000000000:ℚ), (24108680478447/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) (right:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48122043505337/10000000000000:ℚ), (49775791717101/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14147880790569/2500000000000:ℚ), (2936771711309/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1554786443727/10000000000000:ℚ), (1558430760207/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) (right:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6492788189003/10000000000000:ℚ), (3257120288833/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5007728258461/1000000000000:ℚ), (52242646037177/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5007728258461/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight57Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27847/50000 : ℝ)^p+(41/25 : ℝ)^p) (27847/50000 : ℝ) := by
  let v0 : ℝ := (27847/50000 : ℝ)
  have h0 : (⟨(27847/50000:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27847/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1554786443727/10000000000000:ℚ), (1558430760207/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) (right:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(48122043505337/10000000000000:ℚ), (24108680478447/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) (right:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6209603743633/1250000000000:ℚ), (49775791717101/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58419952020099/10000000000000:ℚ), (2936771711309/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6492788189003/10000000000000:ℚ), (3257120288833/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(51905711442433/10000000000000:ℚ), (52242646037177/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (51905711442433/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell19Weight57Data : MinorBoxPowers := ⟨⟨(1554786443727,1558430760207),(1554786443727,1558430760207)⟩,⟨(1554786443727,1558430760207),(1554786443727,1558430760207)⟩,⟨(48122043505337,48217360956894),(48122043505337,48217360956894)⟩,⟨(2512510287993,2524302407300),(2512510287993,2524302407300)⟩,⟨(156916974914432,157018542283570),(157446929185756,157548964421618)⟩⟩

private theorem minor310Cell19Weight57 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(20108583/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight57First p hp y hy)
  have boundY : minorWeight p (27847/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27847/50000 : ℝ) (27847/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27847/50000 : ℝ) y,minorWeight_swap p (27847/50000 : ℝ) (27847/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27847/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell19Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27847/50000:ℚ)) (RatInterval.point_contains (27847/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell19Weight57Data.range (RatInterval.point (27847/50000:ℚ)) (RatInterval.point (27847/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((20108583/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell19Weight58First (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27847/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27847/50000 : ℝ)
  have h2 : (⟨(27847/50000:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27847/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48122043505337/10000000000000:ℚ), (3835307397541/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) (right:=powerIntervalFromScaled (59/25:ℚ) (152886282751832,153412295901640)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48122043505337/10000000000000:ℚ), (76706147950821/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14147880790569/2500000000000:ℚ), (90513254581969/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1554786443727/10000000000000:ℚ), (1558430760207/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) (right:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6492788189003/10000000000000:ℚ), (3257120288833/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(5007728258461/1000000000000:ℚ), (34906744194987/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (5007728258461/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell19Weight58Second (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27847/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27847/50000 : ℝ)
  have h0 : (⟨(27847/50000:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27847/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(147/125:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(522/125:ℚ), (209/50:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1554786443727/10000000000000:ℚ), (1558430760207/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) (right:=powerIntervalFromScaled (27847/50000:ℚ) (1554786443727,1558430760207)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1554786443727/10000000000000:ℚ), (1558430760209/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(914214428911/5000000000000:ℚ), (1838948297047/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(48122043505337/10000000000000:ℚ), (24108680478447/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) (right:=powerIntervalFromScaled (41/25:ℚ) (48122043505337,48217360956894)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(200957653678287/10000000000000:ℚ), (201548568799817/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-39944027988399/2000000000000:ℚ), (-4977967634531/250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-4977967634531/250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell19Weight58Data : MinorBoxPowers := ⟨⟨(1554786443727,1558430760207),(1554786443727,1558430760207)⟩,⟨(48122043505337,48217360956894),(48122043505337,48217360956894)⟩,⟨(0,2),(0,2)⟩,⟨(8986067262851,8989324458550),(8986067262851,8989324458550)⟩,⟨(148975798723425,149070406513317),(149476249215172,149571292709843)⟩⟩

private theorem minor310Cell19Weight58 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(4827267/80000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell19Weight58First p hp y hy)
  have boundY : minorWeight p (27847/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27847/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27847/50000 : ℝ) y,minorWeight_swap p (27847/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27847/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell19Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell19Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27847/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell19Weight58Data.range (RatInterval.point (27847/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((4827267/80000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell19Weight59Corner0 : MinorBoxPowers := ⟨⟨(1980080916760,1984118533242),(1980080916760,1984118533242)⟩,⟨(1980080916760,1984118533242),(1980080916760,1984118533242)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(3006363055597,3018636207534),(3006363055597,3018636207534)⟩,⟨(214717650871391,214872467578489),(215514243231125,215669822003374)⟩⟩
private theorem minor310Cell19Weight59Corner0Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34849139/2500000000 : ℝ)≤minorWeight p (30047/50000 : ℝ) (30047/50000 : ℝ) (86847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (30047/50000:ℚ))
    (RatInterval.point_contains (30047/50000:ℚ)) (RatInterval.point_contains (86847/50000:ℚ))
  have h0 : (((34849139/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight59Corner0.range
    (RatInterval.point (30047/50000:ℚ)) (RatInterval.point (30047/50000:ℚ))
    (RatInterval.point (86847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight59Corner1 : MinorBoxPowers := ⟨⟨(1980080916760,1984118533242),(1980080916760,1984118533242)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(10517011113875,10518814505161),(10517011113875,10518814505161)⟩,⟨(635397605855712,636017898501933),(637763619668622,638386779736713)⟩⟩
private theorem minor310Cell19Weight59Corner1Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34849139/2500000000 : ℝ)≤minorWeight p (30047/50000 : ℝ) (86847/50000 : ℝ) (86847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (30047/50000:ℚ))
    (RatInterval.point_contains (86847/50000:ℚ)) (RatInterval.point_contains (86847/50000:ℚ))
  have h0 : (((34849139/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight59Corner1.range
    (RatInterval.point (30047/50000:ℚ)) (RatInterval.point (86847/50000:ℚ))
    (RatInterval.point (86847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight59Corner2 : MinorBoxPowers := ⟨⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(1980080916760,1984118533242),(1980080916760,1984118533242)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(10517011113875,10518814505161),(10517011113875,10518814505161)⟩,⟨(635397605855712,636017898501933),(637763619668622,638386779736713)⟩⟩
private theorem minor310Cell19Weight59Corner2Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34849139/2500000000 : ℝ)≤minorWeight p (86847/50000 : ℝ) (30047/50000 : ℝ) (86847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86847/50000:ℚ))
    (RatInterval.point_contains (30047/50000:ℚ)) (RatInterval.point_contains (86847/50000:ℚ))
  have h0 : (((34849139/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight59Corner2.range
    (RatInterval.point (86847/50000:ℚ)) (RatInterval.point (30047/50000:ℚ))
    (RatInterval.point (86847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell19Weight59Corner3 : MinorBoxPowers := ⟨⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(57750610238319,57878293390387),(57750610238319,57878293390387)⟩,⟨(36641554385846,36803758078362),(36641554385846,36803758078362)⟩,⟨(1222767122075217,1224149145798990),(1227326285034606,1228714536452343)⟩⟩
private theorem minor310Cell19Weight59Corner3Sound (p : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p) :
    (34849139/2500000000 : ℝ)≤minorWeight p (86847/50000 : ℝ) (86847/50000 : ℝ) (86847/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell19Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86847/50000:ℚ))
    (RatInterval.point_contains (86847/50000:ℚ)) (RatInterval.point_contains (86847/50000:ℚ))
  have h0 : (((34849139/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell19Weight59Corner3.range
    (RatInterval.point (86847/50000:ℚ)) (RatInterval.point (86847/50000:ℚ))
    (RatInterval.point (86847/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell19Weight59 (p x y z : ℝ) (hp : (⟨(397/125:ℚ), (159/50:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30047/50000:ℚ), (86847/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(30047/50000:ℚ), (86847/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(30047/50000:ℚ), (86847/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (34849139/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(397/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(30047/50000:ℚ), (86847/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell19Weight59Corner0Sound p hp) (minor310Cell19Weight59Corner1Sound p hp) (minor310Cell19Weight59Corner2Sound p hp) (minor310Cell19Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((120959/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((128359/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1575365699/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((120959/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((128359/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (96672141/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((19391/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31291/150000 : ℚ) : ℝ))) (hy : (((19391/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31291/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6636121/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((19391/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31291/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((19391/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31291/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(19391/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9313881/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((167141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((183541/150000 : ℚ) : ℝ))) (hy : (((167141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((183541/150000 : ℚ) : ℝ))) (hz : (((167141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((183541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (855399481/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((118459/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130859/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (748775859/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((118459/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130859/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (14372551/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((14641/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36041/150000 : ℚ) : ℝ))) (hy : (((14641/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36041/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5013751/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((14641/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36041/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((14641/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36041/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(14641/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(58587999/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((160141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((190541/150000 : ℚ) : ℝ))) (hy : (((160141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((190541/150000 : ℚ) : ℝ))) (hz : (((160141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((190541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (76431591/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((38653/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44453/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1419923889/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((38653/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44453/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (875906369/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((3297/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13597/50000 : ℚ) : ℝ))) (hy : (((3297/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13597/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2909673/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((3297/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13597/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((3297/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13597/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3297/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(144490429/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((51047/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65847/50000 : ℚ) : ℝ))) (hy : (((51047/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65847/50000 : ℚ) : ℝ))) (hz : (((51047/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65847/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (137142203/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((113459/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((135859/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (335762989/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((113459/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((135859/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1669373007/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((5141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45541/150000 : ℚ) : ℝ))) (hy : (((5141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45541/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(204487/100000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((5141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45541/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((5141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5141/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(175424623/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((146141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((204541/150000 : ℚ) : ℝ))) (hy : (((146141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((204541/150000 : ℚ) : ℝ))) (hz : (((146141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((204541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (617519619/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((110959/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((138359/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2027889/16000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((110959/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((138359/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (79597941/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((391/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50291/150000 : ℚ) : ℝ))) (hy : (((391/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((50291/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5603653/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((391/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50291/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((391/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50291/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(391/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26294569/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((139141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((211541/150000 : ℚ) : ℝ))) (hy : (((139141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((211541/150000 : ℚ) : ℝ))) (hz : (((139141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((211541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (548007431/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((36153/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46953/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (238696061/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36153/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46953/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1519197547/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18347/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18347/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(37589577/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18347/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18347/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(249696771/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((44047/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72847/50000 : ℚ) : ℝ))) (hy : (((44047/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72847/50000 : ℚ) : ℝ))) (hz : (((44047/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72847/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (47160479/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((105959/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143359/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (560774877/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((105959/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((143359/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1450748861/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59791/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59791/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(24769757/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59791/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59791/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(14694021/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((125141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((225541/150000 : ℚ) : ℝ))) (hy : (((125141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((225541/150000 : ℚ) : ℝ))) (hz : (((125141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((225541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (20122873/500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((103459/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145859/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1051920191/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((103459/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145859/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (86643847/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64541/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((64541/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(64288733/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64541/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(171680997/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((118141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((232541/150000 : ℚ) : ℝ))) (hy : (((118141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((232541/150000 : ℚ) : ℝ))) (hz : (((118141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((232541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (34092347/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((33653/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49453/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (492405211/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((33653/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((49453/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (10356021/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23097/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23097/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(82297807/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23097/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23097/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(398606699/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((37047/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79847/50000 : ℚ) : ℝ))) (hy : (((37047/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79847/50000 : ℚ) : ℝ))) (hz : (((37047/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79847/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (57376929/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((98459/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((150859/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (184076527/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((98459/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((150859/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (634141537/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74041/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((74041/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4162353/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74041/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((74041/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(230038407/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((104141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((246541/150000 : ℚ) : ℝ))) (hy : (((104141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((246541/150000 : ℚ) : ℝ))) (hz : (((104141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((246541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (239917781/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((95959/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153359/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (171749703/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((95959/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153359/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (121419009/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((78791/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((78791/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6504049/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((78791/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((78791/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(264106423/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((97141/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((253541/150000 : ℚ) : ℝ))) (hy : (((97141/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((253541/150000 : ℚ) : ℝ))) (hz : (((97141/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((253541/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (184730679/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((31153/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51953/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (159995087/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31153/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51953/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1163095289/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27847/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27847/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(20108583/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27847/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27847/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4827267/80000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((397/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((159/50 : ℚ) : ℝ)))
    (hx : (((30047/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86847/50000 : ℚ) : ℝ))) (hy : (((30047/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86847/50000 : ℚ) : ℝ))) (hz : (((30047/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86847/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (34849139/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell19Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell19Weight59⟩

#print axioms solution
