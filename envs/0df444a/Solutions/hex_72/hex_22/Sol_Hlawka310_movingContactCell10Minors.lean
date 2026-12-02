-- Prove2me | solution 1 for Hlawka310.movingContactCell10Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:39:56.914471+00:00
-- url     : https://prove2.me/submissions/ec7bec55-517f-4cdd-a1fd-8fc75c42ca7c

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

private def minor310Cell10Weight0Corner0 : MinorBoxPowers := ⟨⟨(5235098373883,5239410776084),(5235098373883,5239410776084)⟩,⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(7766348639993,7773216066807),(7766348639993,7773216066807)⟩,⟨(47468298163932,47486115809975),(47485727112498,47503555502664)⟩⟩
private theorem minor310Cell10Weight0Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (795421711/5000000000 : ℝ)≤minorWeight p (122093/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (122093/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((795421711/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight0Corner0.range
    (RatInterval.point (122093/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight0Corner1 : MinorBoxPowers := ⟨⟨(5235098373883,5239410776084),(5235098373883,5239410776084)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(8037537038562,8043678893075),(8037537038562,8043678893075)⟩,⟨(50486011114942,50505711557700),(50504035048119,50523746869605)⟩⟩
private theorem minor310Cell10Weight0Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (795421711/5000000000 : ℝ)≤minorWeight p (122093/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (122093/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((795421711/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight0Corner1.range
    (RatInterval.point (122093/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight0Corner2 : MinorBoxPowers := ⟨⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(8307156759143,8312545601262),(8307156759143,8312545601262)⟩,⟨(50879577831797,50899527089981),(50895529127351,50915488485564)⟩⟩
private theorem minor310Cell10Weight0Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (795421711/5000000000 : ℝ)≤minorWeight p (129493/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (129493/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((795421711/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight0Corner2.range
    (RatInterval.point (129493/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight0Corner3 : MinorBoxPowers := ⟨⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(8597229307080,8601773966649),(8597229307080,8601773966649)⟩,⟨(53981813085491,54003748850714),(53998310014347,54020256460486)⟩⟩
private theorem minor310Cell10Weight0Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (795421711/5000000000 : ℝ)≤minorWeight p (129493/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (129493/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((795421711/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight0Corner3.range
    (RatInterval.point (129493/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight0 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(122093/150000:ℚ), (129493/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (795421711/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight0Corner0Sound p hp) (minor310Cell10Weight0Corner1Sound p hp) (minor310Cell10Weight0Corner2Sound p hp) (minor310Cell10Weight0Corner3Sound p hp)


private def minor310Cell10Weight1Corner0 : MinorBoxPowers := ⟨⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(9660110525137,9661278591047),(9660110525137,9661278591047)⟩,⟨(47852177702675,47870232348583),(47867586472002,47885650646529)⟩⟩
private theorem minor310Cell10Weight1Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1915075651/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (129493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (129493/150000:ℚ))
  have h0 : (((1915075651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (129493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight1Corner1 : MinorBoxPowers := ⟨⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(9997426041700,9997435040403),(9997426041700,9997435040403)⟩,⟨(50879577831797,50899527089981),(50895529127351,50915488485564)⟩⟩
private theorem minor310Cell10Weight1Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1915075651/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (129493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (129493/150000:ℚ))
  have h0 : (((1915075651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (129493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight1Corner2 : MinorBoxPowers := ⟨⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(9535939974846,9536516483247),(9535939974846,9536516483247)⟩,⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(9997426041700,9997435040403),(9997426041700,9997435040403)⟩,⟨(50879577831797,50899527089981),(50895529127351,50915488485564)⟩⟩
private theorem minor310Cell10Weight1Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1915075651/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (129493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (129493/150000:ℚ))
  have h0 : (((1915075651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (129493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight1Corner3 : MinorBoxPowers := ⟨⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(10478602661997,10479226728001),(10478602661997,10479226728001)⟩,⟨(6298997338541,6302702451610),(6298997338541,6302702451610)⟩,⟨(10345287784132,10346520073369),(10345287784132,10346520073369)⟩,⟨(53981813085491,54003748850714),(53998310014347,54020256460486)⟩⟩
private theorem minor310Cell10Weight1Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1915075651/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (129493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (129493/150000:ℚ))
  have h0 : (((1915075651/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (129493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight1 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(122093/150000:ℚ), (129493/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1915075651/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(122093/150000:ℚ), (129493/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight1Corner0Sound p hp) (minor310Cell10Weight1Corner1Sound p hp) (minor310Cell10Weight1Corner2Sound p hp) (minor310Cell10Weight1Corner3Sound p hp)


private theorem minor310Cell10Weight2First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (30157/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (30157/150000 : ℝ)
  have h2 : (⟨(30157/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30157/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(3328458701/2500000000000:ℚ), (64916066071/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18257/150000:ℚ) (13313834804,13426468939)) (right:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(42033345202119/5000000000000:ℚ), (674360000089/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) (right:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42040002119521/5000000000000:ℚ), (21089979019299/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(95851204832507/10000000000000:ℚ), (96507743992313/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(64500841569/10000000000000:ℚ), (64916066071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) (right:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(53406696819/2000000000000:ℚ), (269012177799/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23895548163677/2500000000000:ℚ), (48120355254109/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23895548163677/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight2Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((30157/150000 : ℝ)^p+(197/100 : ℝ)^p) (30157/150000 : ℝ) := by
  let v0 : ℝ := (30157/150000 : ℝ)
  have h0 : (⟨(30157/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30157/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(64500841569/10000000000000:ℚ), (64916066071/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) (right:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(42033345202119/5000000000000:ℚ), (674360000089/80000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) (right:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(84131191245807/10000000000000:ℚ), (21089979019299/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(95909558020219/10000000000000:ℚ), (96507743992313/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(53406696819/2000000000000:ℚ), (269012177799/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4782027292121/500000000000:ℚ), (48120355254109/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4782027292121/500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight2Data : MinorBoxPowers := ⟨⟨(64500841569,64916066071),(64500841569,64916066071)⟩,⟨(64500841569,64916066071),(64500841569,64916066071)⟩,⟨(84066690404238,84295000011125),(84066690404238,84295000011125)⟩,⟨(254649750169,257938921383),(254649750169,257938921383)⟩,⟨(359667701441888,359978322010262),(361315178280266,361627619888862)⟩⟩

private theorem minor310Cell10Weight2 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(717159/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight2First p hp y hy)
  have boundY : minorWeight p (30157/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (30157/150000 : ℝ) (30157/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (30157/150000 : ℝ) y,minorWeight_swap p (30157/150000 : ℝ) (30157/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(30157/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (30157/150000:ℚ)) (RatInterval.point_contains (30157/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell10Weight2Data.range (RatInterval.point (30157/150000:ℚ)) (RatInterval.point (30157/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((717159/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight3First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(18257/150000 : ℝ)^p) (30157/150000 : ℝ) := by
  let v0 : ℝ := (18257/150000 : ℝ)
  have h0 : (⟨(18257/150000:ℚ), (18257/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18257/150000:ℚ)
  let v2 : ℝ := (30157/150000 : ℝ)
  have h2 : (⟨(30157/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30157/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(42033345202119/5000000000000:ℚ), (46316693450423/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) (right:=powerIntervalFromScaled (203/100:ℚ) (92371407043957,92633386900846)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(3328458701/2500000000000:ℚ), (13426468939/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18257/150000:ℚ) (13313834804,13426468939)) (right:=powerIntervalFromScaled (18257/150000:ℚ) (13313834804,13426468939)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(42040002119521/5000000000000:ℚ), (18529362673957/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(95851204832507/10000000000000:ℚ), (21197590899007/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(64500841569/10000000000000:ℚ), (64916066071/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) (right:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(53406696819/2000000000000:ℚ), (269012177799/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23895548163677/2500000000000:ℚ), (5286046050547/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23895548163677/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight3Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((30157/150000 : ℝ)^p+(18257/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (30157/150000 : ℝ)
  have h0 : (⟨(30157/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (30157/150000:ℚ)
  let v2 : ℝ := (18257/150000 : ℝ)
  have h2 : (⟨(18257/150000:ℚ), (18257/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18257/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(64500841569/10000000000000:ℚ), (64916066071/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) (right:=powerIntervalFromScaled (30157/150000:ℚ) (64500841569,64916066071)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(3328458701/2500000000000:ℚ), (13426468939/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18257/150000:ℚ) (13313834804,13426468939)) (right:=powerIntervalFromScaled (18257/150000:ℚ) (13313834804,13426468939)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(77814676373/10000000000000:ℚ), (7834253501/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(17741746213/2000000000000:ℚ), (22405965013/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(42033345202119/5000000000000:ℚ), (674360000089/80000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) (right:=powerIntervalFromScaled (197/100:ℚ) (84066690404238,84295000011125)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(69607219654709/2000000000000:ℚ), (174659240023051/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-349229771315037/10000000000000:ℚ), (-347946474413493/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-347946474413493/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight3Data : MinorBoxPowers := ⟨⟨(64500841569,64916066071),(64500841569,64916066071)⟩,⟨(84066690404238,84295000011125),(84066690404238,84295000011125)⟩,⟨(13313834804,13426468939),(13313834804,13426468939)⟩,⟨(3466099214798,3478964022468),(3466099214798,3478964022468)⟩,⟨(359300092903871,359610307383885),(360944711309032,361256743263359)⟩⟩

private theorem minor310Cell10Weight3 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(18257/150000 : ℝ)^p) : minorWeight p x y z≤(48413069/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(18257/150000:ℚ), (30157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(18257/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight3First p hp y hy)
  have boundY : minorWeight p (30157/150000 : ℝ) y (18257/150000 : ℝ)≤minorWeight p (30157/150000 : ℝ) (197/100 : ℝ) (18257/150000 : ℝ) := by
    rw [minorWeight_swap p (30157/150000 : ℝ) y,minorWeight_swap p (30157/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(30157/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (30157/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (18257/150000:ℚ))
  have exactUpper : ((minor310Cell10Weight3Data.range (RatInterval.point (30157/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (18257/150000:ℚ))).hi:ℝ)≤
      (((48413069/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight4Corner0 : MinorBoxPowers := ⟨⟨(13748975769100,13754553191075),(13748975769100,13754553191075)⟩,⟨(13748975769100,13754553191075),(13748975769100,13754553191075)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(12600858196340,12611083621062),(12600858196340,12611083621062)⟩,⟨(130054211230402,130134628915810),(130176093707234,130256616158053)⟩⟩
private theorem minor310Cell10Weight4Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (174990021/2000000000 : ℝ)≤minorWeight p (166007/150000 : ℝ) (166007/150000 : ℝ) (182407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (166007/150000:ℚ))
    (RatInterval.point_contains (166007/150000:ℚ)) (RatInterval.point_contains (182407/150000:ℚ))
  have h0 : (((174990021/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight4Corner0.range
    (RatInterval.point (166007/150000:ℚ)) (RatInterval.point (166007/150000:ℚ))
    (RatInterval.point (182407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight4Corner1 : MinorBoxPowers := ⟨⟨(13748975769100,13754553191075),(13748975769100,13754553191075)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(14029536961697,14046213945786),(14029536961697,14046213945786)⟩,⟨(153345694463117,153446605362400),(153521205145089,153622273884156)⟩⟩
private theorem minor310Cell10Weight4Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (174990021/2000000000 : ℝ)≤minorWeight p (166007/150000 : ℝ) (182407/150000 : ℝ) (182407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (166007/150000:ℚ))
    (RatInterval.point_contains (182407/150000:ℚ)) (RatInterval.point_contains (182407/150000:ℚ))
  have h0 : (((174990021/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight4Corner1.range
    (RatInterval.point (166007/150000:ℚ)) (RatInterval.point (182407/150000:ℚ))
    (RatInterval.point (182407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight4Corner2 : MinorBoxPowers := ⟨⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(13748975769100,13754553191075),(13748975769100,13754553191075)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(14029536961697,14046213945786),(14029536961697,14046213945786)⟩,⟨(153345694463117,153446605362400),(153521205145089,153622273884156)⟩⟩
private theorem minor310Cell10Weight4Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (174990021/2000000000 : ℝ)≤minorWeight p (182407/150000 : ℝ) (166007/150000 : ℝ) (182407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (182407/150000:ℚ))
    (RatInterval.point_contains (166007/150000:ℚ)) (RatInterval.point_contains (182407/150000:ℚ))
  have h0 : (((174990021/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight4Corner2.range
    (RatInterval.point (182407/150000:ℚ)) (RatInterval.point (166007/150000:ℚ))
    (RatInterval.point (182407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight4Corner3 : MinorBoxPowers := ⟨⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(18481778400853,18496244584323),(18481778400853,18496244584323)⟩,⟨(15620198584316,15644660850656),(15620198584316,15644660850656)⟩,⟨(178168260959483,178291952123534),(178402824570007,178526735173737)⟩⟩
private theorem minor310Cell10Weight4Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (174990021/2000000000 : ℝ)≤minorWeight p (182407/150000 : ℝ) (182407/150000 : ℝ) (182407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (182407/150000:ℚ))
    (RatInterval.point_contains (182407/150000:ℚ)) (RatInterval.point_contains (182407/150000:ℚ))
  have h0 : (((174990021/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight4Corner3.range
    (RatInterval.point (182407/150000:ℚ)) (RatInterval.point (182407/150000:ℚ))
    (RatInterval.point (182407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight4 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(166007/150000:ℚ), (182407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(166007/150000:ℚ), (182407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(166007/150000:ℚ), (182407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (174990021/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(166007/150000:ℚ), (182407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight4Corner0Sound p hp) (minor310Cell10Weight4Corner1Sound p hp) (minor310Cell10Weight4Corner2Sound p hp) (minor310Cell10Weight4Corner3Sound p hp)


private def minor310Cell10Weight5Corner0 : MinorBoxPowers := ⟨⟨(4905417680017,4909864807196),(4905417680017,4909864807196)⟩,⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(7452703670880,7460368995231),(7452703670880,7460368995231)⟩,⟨(46571283996234,46588550771607),(46592778873840,46610058801162)⟩⟩
private theorem minor310Cell10Weight5Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1515198093/10000000000 : ℝ)≤minorWeight p (119593/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (119593/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1515198093/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight5Corner0.range
    (RatInterval.point (119593/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight5Corner1 : MinorBoxPowers := ⟨⟨(4905417680017,4909864807196),(4905417680017,4909864807196)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(7982386912076,7988678942507),(7982386912076,7988678942507)⟩,⟨(52637833775617,52658903500558),(52661049468149,52682134083311)⟩⟩
private theorem minor310Cell10Weight5Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1515198093/10000000000 : ℝ)≤minorWeight p (119593/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (119593/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1515198093/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight5Corner1.range
    (RatInterval.point (119593/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight5Corner2 : MinorBoxPowers := ⟨⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(8343123898047,8348409960118),(8343123898047,8348409960118)⟩,⟨(52302333700543,52323188516606),(52321495082578,52342362158770)⟩⟩
private theorem minor310Cell10Weight5Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1515198093/10000000000 : ℝ)≤minorWeight p (131993/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (131993/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1515198093/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight5Corner2.range
    (RatInterval.point (131993/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight5Corner3 : MinorBoxPowers := ⟨⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(8936091645483,8939606994567),(8936091645483,8939606994567)⟩,⟨(58650576251840,58675581964349),(58671303525519,58696323072555)⟩⟩
private theorem minor310Cell10Weight5Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1515198093/10000000000 : ℝ)≤minorWeight p (131993/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (131993/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((1515198093/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight5Corner3.range
    (RatInterval.point (131993/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight5 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(119593/150000:ℚ), (131993/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1515198093/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight5Corner0Sound p hp) (minor310Cell10Weight5Corner1Sound p hp) (minor310Cell10Weight5Corner2Sound p hp) (minor310Cell10Weight5Corner3Sound p hp)


private def minor310Cell10Weight6Corner0 : MinorBoxPowers := ⟨⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(9326822849533,9329095827516),(9326822849533,9329095827516)⟩,⟨(46252059531185,46269131266652),(46269694459372,46286776955606)⟩⟩
private theorem minor310Cell10Weight6Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1822459877/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (131993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (131993/150000:ℚ))
  have h0 : (((1822459877/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (131993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight6Corner1 : MinorBoxPowers := ⟨⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(9989704667351,9989740646548),(9989704667351,9989740646548)⟩,⟨(52302333700543,52323188516606),(52321495082578,52342362158770)⟩⟩
private theorem minor310Cell10Weight6Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1822459877/10000000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (131993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (131993/150000:ℚ))
  have h0 : (((1822459877/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (131993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight6Corner2 : MinorBoxPowers := ⟨⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(9086786675626,9087893848358),(9086786675626,9087893848358)⟩,⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(9989704667351,9989740646548),(9989704667351,9989740646548)⟩,⟨(52302333700543,52323188516606),(52321495082578,52342362158770)⟩⟩
private theorem minor310Cell10Weight6Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1822459877/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (131993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (131993/150000:ℚ))
  have h0 : (((1822459877/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (131993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight6Corner3 : MinorBoxPowers := ⟨⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(10972583275579,10973880697958),(10972583275579,10973880697958)⟩,⟨(6689306732043,6692729492932),(6689306732043,6692729492932)⟩,⟨(10697169375292,10699699238515),(10697169375292,10699699238515)⟩,⟨(58650576251840,58675581964349),(58671303525519,58696323072555)⟩⟩
private theorem minor310Cell10Weight6Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1822459877/10000000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (131993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (131993/150000:ℚ))
  have h0 : (((1822459877/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (131993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight6 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(119593/150000:ℚ), (131993/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1822459877/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(119593/150000:ℚ), (131993/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight6Corner0Sound p hp) (minor310Cell10Weight6Corner1Sound p hp) (minor310Cell10Weight6Corner2Sound p hp) (minor310Cell10Weight6Corner3Sound p hp)


private theorem minor310Cell10Weight7First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (34907/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (34907/150000 : ℝ)
  have h2 : (⟨(34907/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34907/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(80661499/156250000000:ℚ), (102758741843/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13507/150000:ℚ) (5162335936,5212287856)) (right:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(80111973792379/10000000000000:ℚ), (5020288278761/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) (right:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16023427225663/2000000000000:ℚ), (80427371202019/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91333535186279/10000000000000:ℚ), (9200891265511/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102161218277/10000000000000:ℚ), (102758741843/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) (right:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(211473721833/5000000000000:ℚ), (212916113099/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90907702960081/10000000000000:ℚ), (22896491302861/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90907702960081/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight7Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((34907/150000 : ℝ)^p+(97/50 : ℝ)^p) (34907/150000 : ℝ) := by
  let v0 : ℝ := (34907/150000 : ℝ)
  have h0 : (⟨(34907/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34907/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(102161218277/10000000000000:ℚ), (102758741843/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) (right:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(80111973792379/10000000000000:ℚ), (5020288278761/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) (right:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2506691719083/312500000000:ℚ), (80427371202019/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91444113912147/10000000000000:ℚ), (9200891265511/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(211473721833/5000000000000:ℚ), (212916113099/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(91018281685949/10000000000000:ℚ), (22896491302861/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (91018281685949/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight7Data : MinorBoxPowers := ⟨⟨(102161218277,102758741843),(102161218277,102758741843)⟩,⟨(102161218277,102758741843),(102161218277,102758741843)⟩,⟨(80111973792379,80324612460176),(80111973792379,80324612460176)⟩,⟨(355866460479,360041438860),(355866460479,360041438860)⟩,⟨(332241064640139,332521643196397),(333729821638242,334012017290222)⟩⟩

private theorem minor310Cell10Weight7 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(5418377/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight7First p hp y hy)
  have boundY : minorWeight p (34907/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (34907/150000 : ℝ) (34907/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (34907/150000 : ℝ) y,minorWeight_swap p (34907/150000 : ℝ) (34907/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(34907/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (34907/150000:ℚ)) (RatInterval.point_contains (34907/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell10Weight7Data.range (RatInterval.point (34907/150000:ℚ)) (RatInterval.point (34907/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((5418377/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight8First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(13507/150000 : ℝ)^p) (34907/150000 : ℝ) := by
  let v0 : ℝ := (13507/150000 : ℝ)
  have h0 : (⟨(13507/150000:ℚ), (13507/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13507/150000:ℚ)
  let v2 : ℝ := (34907/150000 : ℝ)
  have h2 : (⟨(34907/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34907/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(80111973792379/10000000000000:ℚ), (19401197490677/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) (right:=powerIntervalFromScaled (103/50:ℚ) (96725965165955,97005987453385)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(80661499/156250000000:ℚ), (325767991/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13507/150000:ℚ) (5162335936,5212287856)) (right:=powerIntervalFromScaled (13507/150000:ℚ) (5162335936,5212287856)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16023427225663/2000000000000:ℚ), (97011199741241/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91333535186279/10000000000000:ℚ), (5549040625199/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(102161218277/10000000000000:ℚ), (102758741843/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) (right:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(211473721833/5000000000000:ℚ), (212916113099/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(90907702960081/10000000000000:ℚ), (55278932530157/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (90907702960081/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight8Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((34907/150000 : ℝ)^p+(13507/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (34907/150000 : ℝ)
  have h0 : (⟨(34907/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34907/150000:ℚ)
  let v2 : ℝ := (13507/150000 : ℝ)
  have h2 : (⟨(13507/150000:ℚ), (13507/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13507/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(102161218277/10000000000000:ℚ), (102758741843/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) (right:=powerIntervalFromScaled (34907/150000:ℚ) (102161218277,102758741843)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(80661499/156250000000:ℚ), (325767991/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13507/150000:ℚ) (5162335936,5212287856)) (right:=powerIntervalFromScaled (13507/150000:ℚ) (5162335936,5212287856)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(107323554213/10000000000000:ℚ), (107971029699/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(61174425901/5000000000000:ℚ), (15439857247/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(80111973792379/10000000000000:ℚ), (5020288278761/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) (right:=powerIntervalFromScaled (97/50:ℚ) (80111973792379,80324612460176)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(331663571500449/10000000000000:ℚ), (33286519403497/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-5199106955987/156250000000:ℚ), (-331540052642473/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-331540052642473/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight8Data : MinorBoxPowers := ⟨⟨(102161218277,102758741843),(102161218277,102758741843)⟩,⟨(80111973792379,80324612460176),(80111973792379,80324612460176)⟩,⟨(5162335936,5212287856),(5162335936,5212287856)⟩,⟨(4026138479557,4038966178016),(4026138479557,4038966178016)⟩,⟨(331566626922275,331846473429912),(333050347308326,333331804712536)⟩⟩

private theorem minor310Cell10Weight8 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(13507/150000 : ℝ)^p) : minorWeight p x y z≤(60907309/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(13507/150000:ℚ), (34907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(13507/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight8First p hp y hy)
  have boundY : minorWeight p (34907/150000 : ℝ) y (13507/150000 : ℝ)≤minorWeight p (34907/150000 : ℝ) (97/50 : ℝ) (13507/150000 : ℝ) := by
    rw [minorWeight_swap p (34907/150000 : ℝ) y,minorWeight_swap p (34907/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(34907/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (34907/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (13507/150000:ℚ))
  have exactUpper : ((minor310Cell10Weight8Data.range (RatInterval.point (34907/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (13507/150000:ℚ))).hi:ℝ)≤
      (((60907309/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight9Corner0 : MinorBoxPowers := ⟨⟨(12009376269186,12012177803690),(12009376269186,12012177803690)⟩,⟨(12009376269186,12012177803690),(12009376269186,12012177803690)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(11421968685749,11427298316696),(11421968685749,11427298316696)⟩,⟨(124587511732032,124663259178845),(124704486552243,124780333334630)⟩⟩
private theorem minor310Cell10Weight9Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (390623963/5000000000 : ℝ)≤minorWeight p (159007/150000 : ℝ) (159007/150000 : ℝ) (189407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (159007/150000:ℚ))
    (RatInterval.point_contains (159007/150000:ℚ)) (RatInterval.point_contains (189407/150000:ℚ))
  have h0 : (((390623963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight9Corner0.range
    (RatInterval.point (159007/150000:ℚ)) (RatInterval.point (159007/150000:ℚ))
    (RatInterval.point (189407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight9Corner1 : MinorBoxPowers := ⟨⟨(12009376269186,12012177803690),(12009376269186,12012177803690)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(13943054219937,13959325534215),(13943054219937,13959325534215)⟩,⟨(168377134415180,168491733416440),(168597082945204,168711884714752)⟩⟩
private theorem minor310Cell10Weight9Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (390623963/5000000000 : ℝ)≤minorWeight p (159007/150000 : ℝ) (189407/150000 : ℝ) (189407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (159007/150000:ℚ))
    (RatInterval.point_contains (189407/150000:ℚ)) (RatInterval.point_contains (189407/150000:ℚ))
  have h0 : (((390623963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight9Corner1.range
    (RatInterval.point (159007/150000:ℚ)) (RatInterval.point (189407/150000:ℚ))
    (RatInterval.point (189407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight9Corner2 : MinorBoxPowers := ⟨⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(12009376269186,12012177803690),(12009376269186,12012177803690)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(13943054219937,13959325534215),(13943054219937,13959325534215)⟩,⟨(168377134415180,168491733416440),(168597082945204,168711884714752)⟩⟩
private theorem minor310Cell10Weight9Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (390623963/5000000000 : ℝ)≤minorWeight p (189407/150000 : ℝ) (159007/150000 : ℝ) (189407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (189407/150000:ℚ))
    (RatInterval.point_contains (159007/150000:ℚ)) (RatInterval.point_contains (189407/150000:ℚ))
  have h0 : (((390623963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight9Corner2.range
    (RatInterval.point (189407/150000:ℚ)) (RatInterval.point (159007/150000:ℚ))
    (RatInterval.point (189407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight9Corner3 : MinorBoxPowers := ⟨⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(20801610792061,20821028821303),(20801610792061,20821028821303)⟩,⟨(17020600067189,17052391910123),(17020600067189,17052391910123)⟩,⟨(217361304305220,217522626143343),(217702601566575,217864259074031)⟩⟩
private theorem minor310Cell10Weight9Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (390623963/5000000000 : ℝ)≤minorWeight p (189407/150000 : ℝ) (189407/150000 : ℝ) (189407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (189407/150000:ℚ))
    (RatInterval.point_contains (189407/150000:ℚ)) (RatInterval.point_contains (189407/150000:ℚ))
  have h0 : (((390623963/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight9Corner3.range
    (RatInterval.point (189407/150000:ℚ)) (RatInterval.point (189407/150000:ℚ))
    (RatInterval.point (189407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight9 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(159007/150000:ℚ), (189407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(159007/150000:ℚ), (189407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(159007/150000:ℚ), (189407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (390623963/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(159007/150000:ℚ), (189407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight9Corner0Sound p hp) (minor310Cell10Weight9Corner1Sound p hp) (minor310Cell10Weight9Corner2Sound p hp) (minor310Cell10Weight9Corner3Sound p hp)


private def minor310Cell10Weight10Corner0 : MinorBoxPowers := ⟨⟨(4590186539155,4594736139662),(4590186539155,4594736139662)⟩,⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(7146194694226,7154595284527),(7146194694226,7154595284527)⟩,⟨(45820535815823,45837344743826),(45845983296374,45862807695356)⟩⟩
private theorem minor310Cell10Weight10Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (719755817/5000000000 : ℝ)≤minorWeight p (39031/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39031/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((719755817/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight10Corner0.range
    (RatInterval.point (39031/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight10Corner1 : MinorBoxPowers := ⟨⟨(4590186539155,4594736139662),(4590186539155,4594736139662)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(7921729767733,7928185435236),(7921729767733,7928185435236)⟩,⟨(54979238527484,55001822246026),(55008073017077,55030675532521)⟩⟩
private theorem minor310Cell10Weight10Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (719755817/5000000000 : ℝ)≤minorWeight p (39031/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39031/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((719755817/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight10Corner1.range
    (RatInterval.point (39031/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight10Corner2 : MinorBoxPowers := ⟨⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(8373516720480,8378715510217),(8373516720480,8378715510217)⟩,⟨(53895489972622,53917369867890),(53917835292588,53939729646975)⟩⟩
private theorem minor310Cell10Weight10Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (719755817/5000000000 : ℝ)≤minorWeight p (44831/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (44831/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((719755817/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight10Corner2.range
    (RatInterval.point (44831/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight10Corner3 : MinorBoxPowers := ⟨⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(9282245936964,9284663580867),(9282245936964,9284663580867)⟩,⟨(63643914954561,63672303141333),(63669342166318,63697747825704)⟩⟩
private theorem minor310Cell10Weight10Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (719755817/5000000000 : ℝ)≤minorWeight p (44831/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (44831/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((719755817/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight10Corner3.range
    (RatInterval.point (44831/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight10 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39031/50000:ℚ), (44831/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (719755817/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight10Corner0Sound p hp) (minor310Cell10Weight10Corner1Sound p hp) (minor310Cell10Weight10Corner2Sound p hp) (minor310Cell10Weight10Corner3Sound p hp)


private def minor310Cell10Weight11Corner0 : MinorBoxPowers := ⟨⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(9000107859944,9003423673905),(9000107859944,9003423673905)⟩,⟨(44814409092911,44830609089279),(44833822005566,44850033699948)⟩⟩
private theorem minor310Cell10Weight11Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1735645653/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (44831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44831/50000:ℚ))
  have h0 : (((1735645653/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight11Corner1 : MinorBoxPowers := ⟨⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(9976837379555,9976918274202),(9976837379555,9976918274202)⟩,⟨(53895489972622,53917369867890),(53917835292588,53939729646975)⟩⟩
private theorem minor310Cell10Weight11Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1735645653/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (44831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44831/50000:ℚ))
  have h0 : (((1735645653/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight11Corner2 : MinorBoxPowers := ⟨⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(8652280694940,8653874382019),(8652280694940,8653874382019)⟩,⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(9976837379555,9976918274202),(9976837379555,9976918274202)⟩,⟨(53895489972622,53917369867890),(53917835292588,53939729646975)⟩⟩
private theorem minor310Cell10Weight11Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1735645653/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (44831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44831/50000:ℚ))
  have h0 : (((1735645653/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight11Corner3 : MinorBoxPowers := ⟨⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(11482201183133,11484223004055),(11482201183133,11484223004055)⟩,⟨(7095792037912,7098889974440),(7095792037912,7098889974440)⟩,⟨(11055671914960,11059565690441),(11055671914960,11059565690441)⟩,⟨(63643914954561,63672303141333),(63669342166318,63697747825704)⟩⟩
private theorem minor310Cell10Weight11Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1735645653/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (44831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44831/50000:ℚ))
  have h0 : (((1735645653/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight11 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39031/50000:ℚ), (44831/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1735645653/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39031/50000:ℚ), (44831/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight11Corner0Sound p hp) (minor310Cell10Weight11Corner1Sound p hp) (minor310Cell10Weight11Corner2Sound p hp) (minor310Cell10Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell10Weight12First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (13219/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (13219/50000 : ℝ)
  have h2 : (⟨(13219/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13219/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1321704293/10000000000000:ℚ), (153390265269/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2919/50000:ℚ) (1321704293,1336808644)) (right:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(76285987629587/10000000000000:ℚ), (38241851521723/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) (right:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1907182733347/250000000000:ℚ), (15327418661743/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86967532640623/10000000000000:ℚ), (8767283474517/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(152576171387/10000000000000:ℚ), (153390265269/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) (right:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(315832674771/5000000000000:ℚ), (25425970371/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21582970845337/2500000000000:ℚ), (21760292348907/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21582970845337/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight12Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13219/50000 : ℝ)^p+(191/100 : ℝ)^p) (13219/50000 : ℝ) := by
  let v0 : ℝ := (13219/50000 : ℝ)
  have h0 : (⟨(13219/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13219/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(152576171387/10000000000000:ℚ), (153390265269/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) (right:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(76285987629587/10000000000000:ℚ), (38241851521723/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) (right:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(38219281900487/5000000000000:ℚ), (15327418661743/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8713996273311/1000000000000:ℚ), (8767283474517/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(315832674771/5000000000000:ℚ), (25425970371/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17300862694767/2000000000000:ℚ), (21760292348907/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17300862694767/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight12Data : MinorBoxPowers := ⟨⟨(152576171387,153390265269),(152576171387,153390265269)⟩,⟨(152576171387,153390265269),(152576171387,153390265269)⟩,⟨(76285987629587,76483703043446),(76285987629587,76483703043446)⟩,⟨(476495751531,481594151297),(476495751531,481594151297)⟩,⟨(306740800676768,306993936812546),(308084445521110,308339015231918)⟩⟩

private theorem minor310Cell10Weight12 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(7850181/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight12First p hp y hy)
  have boundY : minorWeight p (13219/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (13219/50000 : ℝ) (13219/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (13219/50000 : ℝ) y,minorWeight_swap p (13219/50000 : ℝ) (13219/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13219/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (13219/50000:ℚ)) (RatInterval.point_contains (13219/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell10Weight12Data.range (RatInterval.point (13219/50000:ℚ)) (RatInterval.point (13219/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((7850181/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight13First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2919/50000 : ℝ)^p) (13219/50000 : ℝ) := by
  let v0 : ℝ := (2919/50000 : ℝ)
  have h0 : (⟨(2919/50000:ℚ), (2919/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2919/50000:ℚ)
  let v2 : ℝ := (13219/50000 : ℝ)
  have h2 : (⟨(13219/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13219/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(76285987629587/10000000000000:ℚ), (101517268440011/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) (right:=powerIntervalFromScaled (209/100:ℚ) (101218369801765,101517268440011)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1321704293/10000000000000:ℚ), (334202161/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2919/50000:ℚ) (1321704293,1336808644)) (right:=powerIntervalFromScaled (2919/50000:ℚ) (1321704293,1336808644)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1907182733347/250000000000:ℚ), (20303721049731/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(86967532640623/10000000000000:ℚ), (58068642202231/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(152576171387/10000000000000:ℚ), (153390265269/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) (right:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(315832674771/5000000000000:ℚ), (25425970371/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(21582970845337/2500000000000:ℚ), (2887640476373/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (21582970845337/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight13Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13219/50000 : ℝ)^p+(2919/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (13219/50000 : ℝ)
  have h0 : (⟨(13219/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13219/50000:ℚ)
  let v2 : ℝ := (2919/50000 : ℝ)
  have h2 : (⟨(2919/50000:ℚ), (2919/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2919/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(152576171387/10000000000000:ℚ), (153390265269/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) (right:=powerIntervalFromScaled (13219/50000:ℚ) (152576171387,153390265269)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1321704293/10000000000000:ℚ), (334202161/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2919/50000:ℚ) (1321704293,1336808644)) (right:=powerIntervalFromScaled (2919/50000:ℚ) (1321704293,1336808644)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(961861723/62500000000:ℚ), (154727073913/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(7017743131/400000000000:ℚ), (177007772557/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(76285987629587/10000000000000:ℚ), (38241851521723/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) (right:=powerIntervalFromScaled (191/100:ℚ) (76285987629587,76483703043446)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(31582398878649/1000000000000:ℚ), (316948465412041/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-158386510916883/5000000000000:ℚ), (-315646981013933/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-315646981013933/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight13Data : MinorBoxPowers := ⟨⟨(152576171387,153390265269),(152576171387,153390265269)⟩,⟨(76285987629587,76483703043446),(76285987629587,76483703043446)⟩,⟨(1321704293,1336808644),(1321704293,1336808644)⟩,⟨(4576481262069,4589006160008),(4576481262069,4589006160008)⟩,⟨(305722882009781,305974933042422),(307059337242511,307312813106356)⟩⟩

private theorem minor310Cell10Weight13 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2919/50000 : ℝ)^p) : minorWeight p x y z≤(75051729/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2919/50000:ℚ), (13219/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2919/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight13First p hp y hy)
  have boundY : minorWeight p (13219/50000 : ℝ) y (2919/50000 : ℝ)≤minorWeight p (13219/50000 : ℝ) (191/100 : ℝ) (2919/50000 : ℝ) := by
    rw [minorWeight_swap p (13219/50000 : ℝ) y,minorWeight_swap p (13219/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(13219/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (13219/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (2919/50000:ℚ))
  have exactUpper : ((minor310Cell10Weight13Data.range (RatInterval.point (13219/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (2919/50000:ℚ))).hi:ℝ)≤
      (((75051729/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight14Corner0 : MinorBoxPowers := ⟨⟨(10426177458042,10426731781686),(10426177458042,10426731781686)⟩,⟨(10426177458042,10426731781686),(10426177458042,10426731781686)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(10307679578493,10308775654673),(10307679578493,10308775654673)⟩,⟨(121538224146195,121611391542113),(121659756066407,121733025942440)⟩⟩
private theorem minor310Cell10Weight14Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (700454581/10000000000 : ℝ)≤minorWeight p (50669/50000 : ℝ) (50669/50000 : ℝ) (65469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (50669/50000:ℚ))
    (RatInterval.point_contains (50669/50000:ℚ)) (RatInterval.point_contains (65469/50000:ℚ))
  have h0 : (((700454581/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight14Corner0.range
    (RatInterval.point (50669/50000:ℚ)) (RatInterval.point (50669/50000:ℚ))
    (RatInterval.point (65469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight14Corner1 : MinorBoxPowers := ⟨⟨(10426177458042,10426731781686),(10426177458042,10426731781686)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(13804966476227,13820593979020),(13804966476227,13820593979020)⟩,⟨(186929192062240,187061129009061),(187209455596121,187341657986819)⟩⟩
private theorem minor310Cell10Weight14Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (700454581/10000000000 : ℝ)≤minorWeight p (50669/50000 : ℝ) (65469/50000 : ℝ) (65469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (50669/50000:ℚ))
    (RatInterval.point_contains (65469/50000:ℚ)) (RatInterval.point_contains (65469/50000:ℚ))
  have h0 : (((700454581/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight14Corner1.range
    (RatInterval.point (50669/50000:ℚ)) (RatInterval.point (65469/50000:ℚ))
    (RatInterval.point (65469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight14Corner2 : MinorBoxPowers := ⟨⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(10426177458042,10426731781686),(10426177458042,10426731781686)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(13804966476227,13820593979020),(13804966476227,13820593979020)⟩,⟨(186929192062240,187061129009061),(187209455596121,187341657986819)⟩⟩
private theorem minor310Cell10Weight14Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (700454581/10000000000 : ℝ)≤minorWeight p (65469/50000 : ℝ) (50669/50000 : ℝ) (65469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65469/50000:ℚ))
    (RatInterval.point_contains (50669/50000:ℚ)) (RatInterval.point_contains (65469/50000:ℚ))
  have h0 : (((700454581/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight14Corner2.range
    (RatInterval.point (65469/50000:ℚ)) (RatInterval.point (50669/50000:ℚ))
    (RatInterval.point (65469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight14Corner3 : MinorBoxPowers := ⟨⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(23312363570604,23337512865754),(23312363570604,23337512865754)⟩,⟨(18488845909354,18528758829508),(18488845909354,18528758829508)⟩,⟨(263269153690854,263476712416056),(263746906630198,263954957325189)⟩⟩
private theorem minor310Cell10Weight14Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (700454581/10000000000 : ℝ)≤minorWeight p (65469/50000 : ℝ) (65469/50000 : ℝ) (65469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65469/50000:ℚ))
    (RatInterval.point_contains (65469/50000:ℚ)) (RatInterval.point_contains (65469/50000:ℚ))
  have h0 : (((700454581/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight14Corner3.range
    (RatInterval.point (65469/50000:ℚ)) (RatInterval.point (65469/50000:ℚ))
    (RatInterval.point (65469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight14 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(50669/50000:ℚ), (65469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(50669/50000:ℚ), (65469/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(50669/50000:ℚ), (65469/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (700454581/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(50669/50000:ℚ), (65469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight14Corner0Sound p hp) (minor310Cell10Weight14Corner1Sound p hp) (minor310Cell10Weight14Corner2Sound p hp) (minor310Cell10Weight14Corner3Sound p hp)


private def minor310Cell10Weight15Corner0 : MinorBoxPowers := ⟨⟨(4289059925162,4293681706604),(4289059925162,4293681706604)⟩,⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(6846785436747,6855859984329),(6846785436747,6855859984329)⟩,⟨(45212239643551,45228679772084),(45241559556033,45258017415672)⟩⟩
private theorem minor310Cell10Weight15Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (682171907/5000000000 : ℝ)≤minorWeight p (114593/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (114593/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((682171907/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight15Corner0.range
    (RatInterval.point (114593/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight15Corner1 : MinorBoxPowers := ⟨⟨(4289059925162,4293681706604),(4289059925162,4293681706604)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(7855581950283,7862214220652),(7855581950283,7862214220652)⟩,⟨(57518527360310,57542780180496),(57553453809881,57577729778840)⟩⟩
private theorem minor310Cell10Weight15Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (682171907/5000000000 : ℝ)≤minorWeight p (114593/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (114593/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((682171907/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight15Corner1.range
    (RatInterval.point (114593/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight15Corner2 : MinorBoxPowers := ⟨⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(8398327507656,8403454768553),(8398327507656,8403454768553)⟩,⟨(55665729579262,55688761799858),(55691242273668,55714291201854)⟩⟩
private theorem minor310Cell10Weight15Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (682171907/5000000000 : ℝ)≤minorWeight p (136993/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (136993/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((682171907/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight15Corner2.range
    (RatInterval.point (136993/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight15Corner3 : MinorBoxPowers := ⟨⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(9635726223817,9636976504034),(9635726223817,9636976504034)⟩,⟨(68978980870349,69011087326717),(69009610566028,69041738664655)⟩⟩
private theorem minor310Cell10Weight15Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (682171907/5000000000 : ℝ)≤minorWeight p (136993/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (136993/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((682171907/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight15Corner3.range
    (RatInterval.point (136993/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight15 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(114593/150000:ℚ), (136993/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (682171907/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight15Corner0Sound p hp) (minor310Cell10Weight15Corner1Sound p hp) (minor310Cell10Weight15Corner2Sound p hp) (minor310Cell10Weight15Corner3Sound p hp)


private def minor310Cell10Weight16Corner0 : MinorBoxPowers := ⟨⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(8679936120770,8684233780777),(8679936120770,8684233780777)⟩,⟨(43533402716022,43548835315454),(43554172072309,43569617042017)⟩⟩
private theorem minor310Cell10Weight16Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (827095499/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (136993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (136993/150000:ℚ))
  have h0 : (((827095499/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (136993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight16Corner1 : MinorBoxPowers := ⟨⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(9958826685875,9958970352772),(9958826685875,9958970352772)⟩,⟨(55665729579262,55688761799858),(55691242273668,55714291201854)⟩⟩
private theorem minor310Cell10Weight16Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (827095499/5000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (136993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (136993/150000:ℚ))
  have h0 : (((827095499/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (136993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight16Corner2 : MinorBoxPowers := ⟨⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(8232163202437,8234200928287),(8232163202437,8234200928287)⟩,⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(9958826685875,9958970352772),(9958826685875,9958970352772)⟩,⟨(55665729579262,55688761799858),(55691242273668,55714291201854)⟩⟩
private theorem minor310Cell10Weight16Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (827095499/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (136993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (136993/150000:ℚ))
  have h0 : (((827095499/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (136993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight16Corner3 : MinorBoxPowers := ⟨⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(12007716256378,12010515288623),(12007716256378,12010515288623)⟩,⟨(7518804225256,7521532706723),(7518804225256,7521532706723)⟩,⟨(11420822261478,11426147333273),(11420822261478,11426147333273)⟩,⟨(68978980870349,69011087326717),(69009610566028,69041738664655)⟩⟩
private theorem minor310Cell10Weight16Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (827095499/5000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (136993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (136993/150000:ℚ))
  have h0 : (((827095499/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (136993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight16 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(114593/150000:ℚ), (136993/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (827095499/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(114593/150000:ℚ), (136993/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight16Corner0Sound p hp) (minor310Cell10Weight16Corner1Sound p hp) (minor310Cell10Weight16Corner2Sound p hp) (minor310Cell10Weight16Corner3Sound p hp)


private theorem minor310Cell10Weight17First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (44407/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (44407/150000 : ℝ)
  have h2 : (⟨(44407/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44407/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(56572203/5000000000000:ℚ), (21881190699/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4007/150000:ℚ) (113144406,114795850)) (right:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(14517293004853/2000000000000:ℚ), (2910799350967/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) (right:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72586578168671/10000000000000:ℚ), (14597759136233/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20687174778071/2500000000000:ℚ), (83499182259253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(217749111607/10000000000000:ℚ), (21881190699/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) (right:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(225370330513/2500000000000:ℚ), (906756542567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81841942569717/10000000000000:ℚ), (82597700937201/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81841942569717/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight17Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((44407/150000 : ℝ)^p+(47/25 : ℝ)^p) (44407/150000 : ℝ) := by
  let v0 : ℝ := (44407/150000 : ℝ)
  have h0 : (⟨(44407/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44407/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(217749111607/10000000000000:ℚ), (21881190699/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) (right:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(14517293004853/2000000000000:ℚ), (2910799350967/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) (right:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1137565845873/156250000000:ℚ), (14597759136233/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41498402057447/5000000000000:ℚ), (83499182259253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(225370330513/2500000000000:ℚ), (906756542567/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(82090047572327/10000000000000:ℚ), (82597700937201/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (82090047572327/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight17Data : MinorBoxPowers := ⟨⟨(217749111607,218811906990),(217749111607,218811906990)⟩,⟨(217749111607,218811906990),(217749111607,218811906990)⟩,⟨(72586465024265,72769983774175),(72586465024265,72769983774175)⟩,⟨(617265609968,623305846002),(617265609968,623305846002)⟩,⟨(283088232903818,283316371732572),(284299473109970,284528880787583)⟩⟩

private theorem minor310Cell10Weight17 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(22018077/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight17First p hp y hy)
  have boundY : minorWeight p (44407/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (44407/150000 : ℝ) (44407/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (44407/150000 : ℝ) y,minorWeight_swap p (44407/150000 : ℝ) (44407/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(44407/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (44407/150000:ℚ)) (RatInterval.point_contains (44407/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell10Weight17Data.range (RatInterval.point (44407/150000:ℚ)) (RatInterval.point (44407/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((22018077/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight18First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(4007/150000 : ℝ)^p) (44407/150000 : ℝ) := by
  let v0 : ℝ := (4007/150000 : ℝ)
  have h0 : (⟨(4007/150000:ℚ), (4007/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4007/150000:ℚ)
  let v2 : ℝ := (44407/150000 : ℝ)
  have h2 : (⟨(44407/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44407/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(14517293004853/2000000000000:ℚ), (106169542704587/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) (right:=powerIntervalFromScaled (53/25:ℚ) (105850911783196,106169542704587)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(56572203/5000000000000:ℚ), (2295917/200000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4007/150000:ℚ) (113144406,114795850)) (right:=powerIntervalFromScaled (4007/150000:ℚ) (113144406,114795850)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(72586578168671/10000000000000:ℚ), (106169657500437/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(20687174778071/2500000000000:ℚ), (242916176361/20000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(217749111607/10000000000000:ℚ), (21881190699/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) (right:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(225370330513/2500000000000:ℚ), (906756542567/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(81841942569717/10000000000000:ℚ), (7534787928653/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (81841942569717/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight18Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((44407/150000 : ℝ)^p+(4007/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (44407/150000 : ℝ)
  have h0 : (⟨(44407/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44407/150000:ℚ)
  let v2 : ℝ := (4007/150000 : ℝ)
  have h2 : (⟨(4007/150000:ℚ), (4007/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (4007/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(217749111607/10000000000000:ℚ), (21881190699/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) (right:=powerIntervalFromScaled (44407/150000:ℚ) (217749111607,218811906990)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(56572203/5000000000000:ℚ), (2295917/200000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4007/150000:ℚ) (113144406,114795850)) (right:=powerIntervalFromScaled (4007/150000:ℚ) (113144406,114795850)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(217862256013/10000000000000:ℚ), (5473167571/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(124181485927/5000000000000:ℚ), (250452148049/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(14517293004853/2000000000000:ℚ), (2910799350967/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) (right:=powerIntervalFromScaled (47/25:ℚ) (72586465024265,72769983774175)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(300507965200457/10000000000000:ℚ), (150779406380091/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-37663806223541/1250000000000:ℚ), (-37532189131551/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-37532189131551/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight18Data : MinorBoxPowers := ⟨⟨(217749111607,218811906990),(217749111607,218811906990)⟩,⟨(72586465024265,72769983774175),(72586465024265,72769983774175)⟩,⟨(113144406,114795850),(113144406,114795850)⟩,⟨(5115317799874,5127321479365),(5115317799874,5127321479365)⟩,⟨(281670932814524,281897588521534),(282872799293904,283100712573448)⟩⟩

private theorem minor310Cell10Weight18 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(4007/150000 : ℝ)^p) : minorWeight p x y z≤(91016163/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(4007/150000:ℚ), (44407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(4007/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight18First p hp y hy)
  have boundY : minorWeight p (44407/150000 : ℝ) y (4007/150000 : ℝ)≤minorWeight p (44407/150000 : ℝ) (47/25 : ℝ) (4007/150000 : ℝ) := by
    rw [minorWeight_swap p (44407/150000 : ℝ) y,minorWeight_swap p (44407/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(44407/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (44407/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (4007/150000:ℚ))
  have exactUpper : ((minor310Cell10Weight18Data.range (RatInterval.point (44407/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (4007/150000:ℚ))).hi:ℝ)≤
      (((91016163/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight19Corner0 : MinorBoxPowers := ⟨⟨(8990337506118,8991554998094),(8990337506118,8991554998094)⟩,⟨(8990337506118,8991554998094),(8990337506118,8991554998094)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(9254674685441,9257181433399),(9254674685441,9257181433399)⟩,⟨(120789779484538,120862316411940),(120947485217072,121020154898532)⟩⟩
private theorem minor310Cell10Weight19Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (315211109/5000000000 : ℝ)≤minorWeight p (145007/150000 : ℝ) (145007/150000 : ℝ) (203407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (145007/150000:ℚ))
    (RatInterval.point_contains (145007/150000:ℚ)) (RatInterval.point_contains (203407/150000:ℚ))
  have h0 : (((315211109/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight19Corner0.range
    (RatInterval.point (145007/150000:ℚ)) (RatInterval.point (145007/150000:ℚ))
    (RatInterval.point (203407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight19Corner1 : MinorBoxPowers := ⟨⟨(8990337506118,8991554998094),(8990337506118,8991554998094)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(13615464817585,13630216735780),(13615464817585,13630216735780)⟩,⟨(209395818814332,209549343665125),(209768981080133,209922869589040)⟩⟩
private theorem minor310Cell10Weight19Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (315211109/5000000000 : ℝ)≤minorWeight p (145007/150000 : ℝ) (203407/150000 : ℝ) (203407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (145007/150000:ℚ))
    (RatInterval.point_contains (203407/150000:ℚ)) (RatInterval.point_contains (203407/150000:ℚ))
  have h0 : (((315211109/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight19Corner1.range
    (RatInterval.point (145007/150000:ℚ)) (RatInterval.point (203407/150000:ℚ))
    (RatInterval.point (203407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight19Corner2 : MinorBoxPowers := ⟨⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(8990337506118,8991554998094),(8990337506118,8991554998094)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(13615464817585,13630216735780),(13615464817585,13630216735780)⟩,⟨(209395818814332,209549343665125),(209768981080133,209922869589040)⟩⟩
private theorem minor310Cell10Weight19Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (315211109/5000000000 : ℝ)≤minorWeight p (203407/150000 : ℝ) (145007/150000 : ℝ) (203407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203407/150000:ℚ))
    (RatInterval.point_contains (145007/150000:ℚ)) (RatInterval.point_contains (203407/150000:ℚ))
  have h0 : (((315211109/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight19Corner2.range
    (RatInterval.point (203407/150000:ℚ)) (RatInterval.point (145007/150000:ℚ))
    (RatInterval.point (203407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight19Corner3 : MinorBoxPowers := ⟨⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(26022100837283,26053822736798),(26022100837283,26053822736798)⟩,⟨(20025629132656,20074482850979),(20025629132656,20074482850979)⟩,⟨(316740166496619,317004004874928),(317389704538532,317654240772444)⟩⟩
private theorem minor310Cell10Weight19Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (315211109/5000000000 : ℝ)≤minorWeight p (203407/150000 : ℝ) (203407/150000 : ℝ) (203407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203407/150000:ℚ))
    (RatInterval.point_contains (203407/150000:ℚ)) (RatInterval.point_contains (203407/150000:ℚ))
  have h0 : (((315211109/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight19Corner3.range
    (RatInterval.point (203407/150000:ℚ)) (RatInterval.point (203407/150000:ℚ))
    (RatInterval.point (203407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight19 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(145007/150000:ℚ), (203407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(145007/150000:ℚ), (203407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(145007/150000:ℚ), (203407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (315211109/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(145007/150000:ℚ), (203407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight19Corner0Sound p hp) (minor310Cell10Weight19Corner1Sound p hp) (minor310Cell10Weight19Corner2Sound p hp) (minor310Cell10Weight19Corner3Sound p hp)


private def minor310Cell10Weight20Corner0 : MinorBoxPowers := ⟨⟨(4001693871192,4006359465207),(4001693871192,4006359465207)⟩,⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(6554439171978,6564127702857),(6554439171978,6564127702857)⟩,⟨(44743107650686,44759264698972),(44776251975833,44792428985040)⟩⟩
private theorem minor310Cell10Weight20Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1290185613/10000000000 : ℝ)≤minorWeight p (112093/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (112093/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1290185613/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight20Corner0.range
    (RatInterval.point (112093/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight20Corner1 : MinorBoxPowers := ⟨⟨(4001693871192,4006359465207),(4001693871192,4006359465207)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(7783961482313,7790782775942),(7783961482313,7790782775942)⟩,⟨(60264449463553,60290537600865),(60305989578394,60332105715442)⟩⟩
private theorem minor310Cell10Weight20Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1290185613/10000000000 : ℝ)≤minorWeight p (112093/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (112093/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1290185613/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight20Corner1.range
    (RatInterval.point (112093/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight20Corner2 : MinorBoxPowers := ⟨⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(8417549986951,8422621654223),(8417549986951,8422621654223)⟩,⟨(57620282464348,57644602740666),(57648954765829,57673294057598)⟩⟩
private theorem minor310Cell10Weight20Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1290185613/10000000000 : ℝ)≤minorWeight p (139493/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (139493/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1290185613/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight20Corner2.range
    (RatInterval.point (139493/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight20Corner3 : MinorBoxPowers := ⟨⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(9996566167552,9996578171908),(9996566167552,9996578171908)⟩,⟨(74673550779161,74709735767901),(74709919917613,74746131299814)⟩⟩
private theorem minor310Cell10Weight20Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1290185613/10000000000 : ℝ)≤minorWeight p (139493/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (139493/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((1290185613/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight20Corner3.range
    (RatInterval.point (139493/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight20 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(112093/150000:ℚ), (139493/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1290185613/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight20Corner0Sound p hp) (minor310Cell10Weight20Corner1Sound p hp) (minor310Cell10Weight20Corner2Sound p hp) (minor310Cell10Weight20Corner3Sound p hp)


private def minor310Cell10Weight21Corner0 : MinorBoxPowers := ⟨⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(8366277865335,8371497476234),(8366277865335,8371497476234)⟩,⟨(42403722470492,42418485859622),(42425450188466,42440226381033)⟩⟩
private theorem minor310Cell10Weight21Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (394423323/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (139493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (139493/150000:ℚ))
  have h0 : (((394423323/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (139493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight21Corner1 : MinorBoxPowers := ⟨⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(9935676103687,9935900290041),(9935676103687,9935900290041)⟩,⟨(57620282464348,57644602740666),(57648954765829,57673294057598)⟩⟩
private theorem minor310Cell10Weight21Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (394423323/2500000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (139493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (139493/150000:ℚ))
  have h0 : (((394423323/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (139493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight21Corner2 : MinorBoxPowers := ⟨⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(7826175952565,7828616896112),(7826175952565,7828616896112)⟩,⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(9935676103687,9935900290041),(9935676103687,9935900290041)⟩,⟨(57620282464348,57644602740666),(57648954765829,57673294057598)⟩⟩
private theorem minor310Cell10Weight21Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (394423323/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (139493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (139493/150000:ℚ))
  have h0 : (((394423323/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (139493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight21Corner3 : MinorBoxPowers := ⟨⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(12549388889820,12553019735396),(12549388889820,12553019735396)⟩,⟨(7958695203979,7961007409378),(7958695203979,7961007409378)⟩,⟨(11792646997013,11799471787380),(11792646997013,11799471787380)⟩,⟨(74673550779161,74709735767901),(74709919917613,74746131299814)⟩⟩
private theorem minor310Cell10Weight21Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (394423323/2500000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (139493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (139493/150000:ℚ))
  have h0 : (((394423323/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (139493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight21 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(112093/150000:ℚ), (139493/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (394423323/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(112093/150000:ℚ), (139493/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight21Corner0Sound p hp) (minor310Cell10Weight21Corner1Sound p hp) (minor310Cell10Weight21Corner2Sound p hp) (minor310Cell10Weight21Corner3Sound p hp)


private theorem minor310Cell10Weight22First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (49157/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (49157/150000 : ℝ)
  have h2 : (⟨(49157/150000:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (49157/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (150529463661/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(69011144064499/10000000000000:ℚ), (69181171835053/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) (right:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69011144064499/10000000000000:ℚ), (555857846099/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9834088029191/1250000000000:ℚ), (79487671992157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(299718455777/10000000000000:ℚ), (150529463661/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) (right:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(310208601729/2500000000000:ℚ), (1247588194823/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15485023207741/2000000000000:ℚ), (78246837585241/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15485023207741/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight22Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((49157/150000 : ℝ)^p+(37/20 : ℝ)^p) (49157/150000 : ℝ) := by
  let v0 : ℝ := (49157/150000 : ℝ)
  have h0 : (⟨(49157/150000:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (49157/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(299718455777/10000000000000:ℚ), (150529463661/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) (right:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(69011144064499/10000000000000:ℚ), (69181171835053/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) (right:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17327715630069/2500000000000:ℚ), (555857846099/80000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39507191636557/5000000000000:ℚ), (79487671992157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(310208601729/2500000000000:ℚ), (1247588194823/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(77766795078291/10000000000000:ℚ), (78246837585241/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (77766795078291/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight22Data : MinorBoxPowers := ⟨⟨(299718455777,301058927322),(299718455777,301058927322)⟩,⟨(299718455777,301058927322),(299718455777,301058927322)⟩,⟨(69011144064499,69181171835053),(69011144064499,69181171835053)⟩,⟨(778844086780,785826326053),(778844086780,785826326053)⟩,⟨(261205670133991,261411106378049),(262296338690217,262502896298486)⟩⟩

private theorem minor310Cell10Weight22 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(15042291/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight22First p hp y hy)
  have boundY : minorWeight p (49157/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (49157/150000 : ℝ) (49157/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (49157/150000 : ℝ) y,minorWeight_swap p (49157/150000 : ℝ) (49157/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(49157/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (49157/150000:ℚ)) (RatInterval.point_contains (49157/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell10Weight22Data.range (RatInterval.point (49157/150000:ℚ)) (RatInterval.point (49157/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((15042291/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight23First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (49157/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (49157/150000 : ℝ)
  have h2 : (⟨(49157/150000:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (49157/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(69011144064499/10000000000000:ℚ), (4438605115073/400000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) (right:=powerIntervalFromScaled (43/20:ℚ) (110625886550554,110965127876825)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(69011144064499/10000000000000:ℚ), (110965127876827/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9834088029191/1250000000000:ℚ), (126944106291091/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(299718455777/10000000000000:ℚ), (150529463661/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) (right:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(310208601729/2500000000000:ℚ), (1247588194823/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(15485023207741/2000000000000:ℚ), (5028130875367/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (15485023207741/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight23Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((49157/150000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (49157/150000 : ℝ)
  have h0 : (⟨(49157/150000:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (49157/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(299718455777/10000000000000:ℚ), (150529463661/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) (right:=powerIntervalFromScaled (49157/150000:ℚ) (299718455777,301058927322)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(299718455777/10000000000000:ℚ), (75264731831/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(68335807917/2000000000000:ℚ), (344411412859/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(69011144064499/10000000000000:ℚ), (69181171835053/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) (right:=powerIntervalFromScaled (37/20:ℚ) (69011144064499,69181171835053)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(11428245457081/400000000000:ℚ), (14334338804223/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-2290760776359/80000000000:ℚ), (-142680862507083/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-142680862507083/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight23Data : MinorBoxPowers := ⟨⟨(299718455777,301058927322),(299718455777,301058927322)⟩,⟨(69011144064499,69181171835053),(69011144064499,69181171835053)⟩,⟨(0,2),(0,2)⟩,⟨(5641176924939,5652480299914),(5641176924939,5652480299914)⟩,⟨(259317299921321,259520797249154),(260396322315481,260600927143290)⟩⟩

private theorem minor310Cell10Weight23 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(108987721/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (49157/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight23First p hp y hy)
  have boundY : minorWeight p (49157/150000 : ℝ) y (0 : ℝ)≤minorWeight p (49157/150000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (49157/150000 : ℝ) y,minorWeight_swap p (49157/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(49157/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (49157/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight23Data.range (RatInterval.point (49157/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((108987721/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell10Weight24Corner0 : MinorBoxPowers := ⟨⟨(7695169456653,7697734865331),(7695169456653,7697734865331)⟩,⟨(7695169456653,7697734865331),(7695169456653,7697734865331)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(8264126398447,8269637490994),(8264126398447,8269637490994)⟩,⟨(122300625618829,122374436382850),(122506351349435,122580335915996)⟩⟩
private theorem minor310Cell10Weight24Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (70569771/1250000000 : ℝ)≤minorWeight p (138007/150000 : ℝ) (138007/150000 : ℝ) (210407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (138007/150000:ℚ))
    (RatInterval.point_contains (138007/150000:ℚ)) (RatInterval.point_contains (210407/150000:ℚ))
  have h0 : (((70569771/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight24Corner0.range
    (RatInterval.point (138007/150000:ℚ)) (RatInterval.point (138007/150000:ℚ))
    (RatInterval.point (210407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight24Corner1 : MinorBoxPowers := ⟨⟨(7695169456653,7697734865331),(7695169456653,7697734865331)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(13374815836642,13388469262949),(13374815836642,13388469262949)⟩,⟨(236236417914142,236416492230628),(236727099643375,236907666435700)⟩⟩
private theorem minor310Cell10Weight24Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (70569771/1250000000 : ℝ)≤minorWeight p (138007/150000 : ℝ) (210407/150000 : ℝ) (210407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (138007/150000:ℚ))
    (RatInterval.point_contains (210407/150000:ℚ)) (RatInterval.point_contains (210407/150000:ℚ))
  have h0 : (((70569771/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight24Corner1.range
    (RatInterval.point (138007/150000:ℚ)) (RatInterval.point (210407/150000:ℚ))
    (RatInterval.point (210407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight24Corner2 : MinorBoxPowers := ⟨⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(7695169456653,7697734865331),(7695169456653,7697734865331)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(13374815836642,13388469262949),(13374815836642,13388469262949)⟩,⟨(236236417914142,236416492230628),(236727099643375,236907666435700)⟩⟩
private theorem minor310Cell10Weight24Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (70569771/1250000000 : ℝ)≤minorWeight p (210407/150000 : ℝ) (138007/150000 : ℝ) (210407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (210407/150000:ℚ))
    (RatInterval.point_contains (138007/150000:ℚ)) (RatInterval.point_contains (210407/150000:ℚ))
  have h0 : (((70569771/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight24Corner2.range
    (RatInterval.point (210407/150000:ℚ)) (RatInterval.point (138007/150000:ℚ))
    (RatInterval.point (210407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight24Corner3 : MinorBoxPowers := ⟨⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(28938927045741,28978126280963),(28938927045741,28978126280963)⟩,⟨(21631625190220,21690267133205),(21631625190220,21690267133205)⟩,⟨(378694493354759,379026254027194),(379557449689642,379890174723640)⟩⟩
private theorem minor310Cell10Weight24Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (70569771/1250000000 : ℝ)≤minorWeight p (210407/150000 : ℝ) (210407/150000 : ℝ) (210407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (210407/150000:ℚ))
    (RatInterval.point_contains (210407/150000:ℚ)) (RatInterval.point_contains (210407/150000:ℚ))
  have h0 : (((70569771/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight24Corner3.range
    (RatInterval.point (210407/150000:ℚ)) (RatInterval.point (210407/150000:ℚ))
    (RatInterval.point (210407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight24 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(138007/150000:ℚ), (210407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(138007/150000:ℚ), (210407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(138007/150000:ℚ), (210407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (70569771/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(138007/150000:ℚ), (210407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight24Corner0Sound p hp) (minor310Cell10Weight24Corner1Sound p hp) (minor310Cell10Weight24Corner2Sound p hp) (minor310Cell10Weight24Corner3Sound p hp)


private def minor310Cell10Weight25Corner0 : MinorBoxPowers := ⟨⟨(3727745489445,3732428415908),(3727745489445,3732428415908)⟩,⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(6269118706882,6279362593817),(6269118706882,6279362593817)⟩,⟨(44410371372560,44426328361671),(44447323400948,44463302578045)⟩⟩
private theorem minor310Cell10Weight25Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1217459121/10000000000 : ℝ)≤minorWeight p (36531/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36531/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1217459121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight25Corner0.range
    (RatInterval.point (36531/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight25Corner1 : MinorBoxPowers := ⟨⟨(3727745489445,3732428415908),(3727745489445,3732428415908)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(7706888115740,7713910256270),(7706888115740,7713910256270)⟩,⟨(63226193036561,63254294532092),(63274919607954,63303054511343)⟩⟩
private theorem minor310Cell10Weight25Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1217459121/10000000000 : ℝ)≤minorWeight p (36531/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36531/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1217459121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight25Corner1.range
    (RatInterval.point (36531/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight25Corner2 : MinorBoxPowers := ⟨⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(8431179316055,8436211472991),(8431179316055,8436211472991)⟩,⟨(59766925076732,59792678400147),(59798757263021,59824531978402)⟩⟩
private theorem minor310Cell10Weight25Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1217459121/10000000000 : ℝ)≤minorWeight p (47331/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47331/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1217459121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight25Corner2.range
    (RatInterval.point (47331/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight25Corner3 : MinorBoxPowers := ⟨⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(10363500631358,10364799058799),(10363500631358,10364799058799)⟩,⟨(80746039264981,80786688752387),(80788720713658,80829401980311)⟩⟩
private theorem minor310Cell10Weight25Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1217459121/10000000000 : ℝ)≤minorWeight p (47331/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47331/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1217459121/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight25Corner3.range
    (RatInterval.point (47331/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight25 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36531/50000:ℚ), (47331/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1217459121/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight25Corner0Sound p hp) (minor310Cell10Weight25Corner1Sound p hp) (minor310Cell10Weight25Corner2Sound p hp) (minor310Cell10Weight25Corner3Sound p hp)


private def minor310Cell10Weight26Corner0 : MinorBoxPowers := ⟨⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(8059102986791,8065185757015),(8059102986791,8065185757015)⟩,⟨(41420562263446,41434749138465),(41442870526269,41457070420719)⟩⟩
private theorem minor310Cell10Weight26Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (188223161/1250000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (47331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47331/50000:ℚ))
  have h0 : (((188223161/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight26Corner1 : MinorBoxPowers := ⟨⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(9907390167016,9907712478814),(9907390167016,9907712478814)⟩,⟨(59766925076732,59792678400147),(59798757263021,59824531978402)⟩⟩
private theorem minor310Cell10Weight26Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (188223161/1250000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (47331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47331/50000:ℚ))
  have h0 : (((188223161/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight26Corner2 : MinorBoxPowers := ⟨⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(7434061292551,7436866267086),(7434061292551,7436866267086)⟩,⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(9907390167016,9907712478814),(9907390167016,9907712478814)⟩,⟨(59766925076732,59792678400147),(59798757263021,59824531978402)⟩⟩
private theorem minor310Cell10Weight26Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (188223161/1250000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (47331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47331/50000:ℚ))
  have h0 : (((188223161/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight26Corner3 : MinorBoxPowers := ⟨⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(13107479994383,13111999062944),(13107479994383,13111999062944)⟩,⟨(8415817810069,8417664696725),(8415817810069,8417664696725)⟩,⟨(12171172434243,12179566396210),(12171172434243,12179566396210)⟩,⟨(80746039264981,80786688752387),(80788720713658,80829401980311)⟩⟩
private theorem minor310Cell10Weight26Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (188223161/1250000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (47331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47331/50000:ℚ))
  have h0 : (((188223161/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight26 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36531/50000:ℚ), (47331/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (188223161/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36531/50000:ℚ), (47331/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight26Corner0Sound p hp) (minor310Cell10Weight26Corner1Sound p hp) (minor310Cell10Weight26Corner2Sound p hp) (minor310Cell10Weight26Corner3Sound p hp)


private theorem minor310Cell10Weight27First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (17969/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (17969/50000 : ℝ)
  have h2 : (⟨(17969/50000:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17969/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (25137337551/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(819472098579/125000000000:ℚ), (6571498964877/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) (right:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(819472098579/125000000000:ℚ), (33058593524793/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18683963847601/2500000000000:ℚ), (75638061984727/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(400554370991/10000000000000:ℚ), (25137337551/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) (right:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(829147547951/5000000000000:ℚ), (833353014491/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(36534574680711/5000000000000:ℚ), (2959190675553/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (36534574680711/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight27Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17969/50000 : ℝ)^p+(91/50 : ℝ)^p) (17969/50000 : ℝ) := by
  let v0 : ℝ := (17969/50000 : ℝ)
  have h0 : (⟨(17969/50000:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17969/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(400554370991/10000000000000:ℚ), (25137337551/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) (right:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(819472098579/125000000000:ℚ), (6571498964877/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) (right:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(65958322257311/10000000000000:ℚ), (33058593524793/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37596243686667/5000000000000:ℚ), (75638061984727/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(829147547951/5000000000000:ℚ), (833353014491/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2297680667011/312500000000:ℚ), (2959190675553/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2297680667011/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight27Data : MinorBoxPowers := ⟨⟨(400554370991,402197400816),(400554370991,402197400816)⟩,⟨(400554370991,402197400816),(400554370991,402197400816)⟩,⟨(65557767886320,65714989648770),(65557767886320,65714989648770)⟩,⟨(961849964184,969756952584),(961849964184,969756952584)⟩,⟨(241016496306934,241201378569729),(241997579738598,242183451647834)⟩⟩

private theorem minor310Cell10Weight27 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(10059031/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight27First p hp y hy)
  have boundY : minorWeight p (17969/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (17969/50000 : ℝ) (17969/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (17969/50000 : ℝ) y,minorWeight_swap p (17969/50000 : ℝ) (17969/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17969/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (17969/50000:ℚ)) (RatInterval.point_contains (17969/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell10Weight27Data.range (RatInterval.point (17969/50000:ℚ)) (RatInterval.point (17969/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((10059031/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight28First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (17969/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (17969/50000 : ℝ)
  have h2 : (⟨(17969/50000:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17969/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(819472098579/125000000000:ℚ), (57953173157127/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) (right:=powerIntervalFromScaled (109/50:ℚ) (115545594096495,115906346314254)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(819472098579/125000000000:ℚ), (7244146644641/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18683963847601/2500000000000:ℚ), (132596860183509/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(400554370991/10000000000000:ℚ), (25137337551/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) (right:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(829147547951/5000000000000:ℚ), (833353014491/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(36534574680711/5000000000000:ℚ), (130938565087607/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (36534574680711/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight28Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17969/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (17969/50000 : ℝ)
  have h0 : (⟨(17969/50000:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17969/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(400554370991/10000000000000:ℚ), (25137337551/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) (right:=powerIntervalFromScaled (17969/50000:ℚ) (400554370991,402197400816)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(400554370991/10000000000000:ℚ), (201098700409/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(456631982929/10000000000000:ℚ), (57514228317/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(819472098579/125000000000:ℚ), (6571498964877/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) (right:=powerIntervalFromScaled (91/50:ℚ) (65557767886320,65714989648770)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(67852289762341/2500000000000:ℚ), (272322917104503/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-135933142560787/5000000000000:ℚ), (-67737261305707/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-67737261305707/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight28Data : MinorBoxPowers := ⟨⟨(400554370991,402197400816),(400554370991,402197400816)⟩,⟨(65557767886320,65714989648770),(65557767886320,65714989648770)⟩,⟨(0,2),(0,2)⟩,⟨(6152835929682,6163293268055),(6152835929682,6163293268055)⟩,⟨(238575210135531,238757633993533),(239542248846818,239725645807273)⟩⟩

private theorem minor310Cell10Weight28 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(12916877/500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17969/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight28First p hp y hy)
  have boundY : minorWeight p (17969/50000 : ℝ) y (0 : ℝ)≤minorWeight p (17969/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (17969/50000 : ℝ) y,minorWeight_swap p (17969/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(17969/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (17969/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight28Data.range (RatInterval.point (17969/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((12916877/500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight29Corner0 : MinorBoxPowers := ⟨⟨(6533456360052,6536995434103),(6533456360052,6536995434103)⟩,⟨(6533456360052,6536995434103),(6533456360052,6536995434103)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(7336231358400,7344181361154),(7336231358400,7344181361154)⟩,⟨(126075301954519,126152314805362),(126332431730984,126409663707874)⟩⟩
private theorem minor310Cell10Weight29Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (486726949/10000000000 : ℝ)≤minorWeight p (43669/50000 : ℝ) (43669/50000 : ℝ) (72469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (43669/50000:ℚ))
    (RatInterval.point_contains (43669/50000:ℚ)) (RatInterval.point_contains (72469/50000:ℚ))
  have h0 : (((486726949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight29Corner0.range
    (RatInterval.point (43669/50000:ℚ)) (RatInterval.point (43669/50000:ℚ))
    (RatInterval.point (72469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight29Corner1 : MinorBoxPowers := ⟨⟨(6533456360052,6536995434103),(6533456360052,6536995434103)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(13083365607741,13095709110801),(13083365607741,13095709110801)⟩,⟨(267959547493861,268171945181291),(268589933559587,268802983117925)⟩⟩
private theorem minor310Cell10Weight29Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (486726949/10000000000 : ℝ)≤minorWeight p (43669/50000 : ℝ) (72469/50000 : ℝ) (72469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (43669/50000:ℚ))
    (RatInterval.point_contains (72469/50000:ℚ)) (RatInterval.point_contains (72469/50000:ℚ))
  have h0 : (((486726949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight29Corner1.range
    (RatInterval.point (43669/50000:ℚ)) (RatInterval.point (72469/50000:ℚ))
    (RatInterval.point (72469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight29Corner2 : MinorBoxPowers := ⟨⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(6533456360052,6536995434103),(6533456360052,6536995434103)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(13083365607741,13095709110801),(13083365607741,13095709110801)⟩,⟨(267959547493861,268171945181291),(268589933559587,268802983117925)⟩⟩
private theorem minor310Cell10Weight29Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (486726949/10000000000 : ℝ)≤minorWeight p (72469/50000 : ℝ) (43669/50000 : ℝ) (72469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72469/50000:ℚ))
    (RatInterval.point_contains (43669/50000:ℚ)) (RatInterval.point_contains (72469/50000:ℚ))
  have h0 : (((486726949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight29Corner2.range
    (RatInterval.point (72469/50000:ℚ)) (RatInterval.point (43669/50000:ℚ))
    (RatInterval.point (72469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight29Corner3 : MinorBoxPowers := ⟨⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(32070985804374,32118631936005),(32070985804374,32118631936005)⟩,⟨(23307492994559,23376797804814),(23307492994559,23376797804814)⟩,⟨(450127369144620,450540468786703),(451252426866659,451666830699303)⟩⟩
private theorem minor310Cell10Weight29Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (486726949/10000000000 : ℝ)≤minorWeight p (72469/50000 : ℝ) (72469/50000 : ℝ) (72469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72469/50000:ℚ))
    (RatInterval.point_contains (72469/50000:ℚ)) (RatInterval.point_contains (72469/50000:ℚ))
  have h0 : (((486726949/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight29Corner3.range
    (RatInterval.point (72469/50000:ℚ)) (RatInterval.point (72469/50000:ℚ))
    (RatInterval.point (72469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight29 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(43669/50000:ℚ), (72469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(43669/50000:ℚ), (72469/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(43669/50000:ℚ), (72469/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (486726949/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(43669/50000:ℚ), (72469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight29Corner0Sound p hp) (minor310Cell10Weight29Corner1Sound p hp) (minor310Cell10Weight29Corner2Sound p hp) (minor310Cell10Weight29Corner3Sound p hp)


private def minor310Cell10Weight30Corner0 : MinorBoxPowers := ⟨⟨(3466872991745,3471548622379),(3466872991745,3471548622379)⟩,⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(5990786367854,6001528342710),(5990786367854,6001528342710)⟩,⟨(44211773701426,44227611568952),(44252547351502,44268409658104)⟩⟩
private theorem minor310Cell10Weight30Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (229303861/2000000000 : ℝ)≤minorWeight p (107093/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (107093/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((229303861/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight30Corner0.range
    (RatInterval.point (107093/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight30Corner1 : MinorBoxPowers := ⟨⟨(3466872991745,3471548622379),(3466872991745,3471548622379)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(7624383389515,7631617551000),(7624383389515,7631617551000)⟩,⟨(66413377269958,66443682715720),(66469916840875,66500261722262)⟩⟩
private theorem minor310Cell10Weight30Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (229303861/2000000000 : ℝ)≤minorWeight p (107093/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (107093/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((229303861/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight30Corner1.range
    (RatInterval.point (107093/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight30Corner2 : MinorBoxPowers := ⟨⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(8439212070813,8444220905451),(8439212070813,8444220905451)⟩,⟨(62113979249958,62141320666748),(62148978931869,62176344194452)⟩⟩
private theorem minor310Cell10Weight30Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (229303861/2000000000 : ℝ)≤minorWeight p (144493/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (144493/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((229303861/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight30Corner2.range
    (RatInterval.point (144493/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight30Corner3 : MinorBoxPowers := ⟨⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(10737775577586,10740457826802),(10737775577586,10740457826802)⟩,⟨(87215511473028,87261038402416),(87265115539092,87310680324245)⟩⟩
private theorem minor310Cell10Weight30Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (229303861/2000000000 : ℝ)≤minorWeight p (144493/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (144493/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((229303861/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight30Corner3.range
    (RatInterval.point (144493/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight30 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(107093/150000:ℚ), (144493/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (229303861/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight30Corner0Sound p hp) (minor310Cell10Weight30Corner1Sound p hp) (minor310Cell10Weight30Corner2Sound p hp) (minor310Cell10Weight30Corner3Sound p hp)


private def minor310Cell10Weight31Corner0 : MinorBoxPowers := ⟨⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(7758381028614,7765269279191),(7758381028614,7765269279191)⟩,⟨(40579633108737,40593331331928),(40602161156176,40615872415705)⟩⟩
private theorem minor310Cell10Weight31Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (57525263/400000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (144493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (144493/150000:ℚ))
  have h0 : (((57525263/400000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (144493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight31Corner1 : MinorBoxPowers := ⟨⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(9873974435392,9874412305542),(9873974435392,9874412305542)⟩,⟨(62113979249958,62141320666748),(62148978931869,62176344194452)⟩⟩
private theorem minor310Cell10Weight31Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (57525263/400000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (144493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (144493/150000:ℚ))
  have h0 : (((57525263/400000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (144493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight31Corner2 : MinorBoxPowers := ⟨⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(7055562170620,7058693603414),(7055562170620,7058693603414)⟩,⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(9873974435392,9874412305542),(9873974435392,9874412305542)⟩,⟨(62113979249958,62141320666748),(62148978931869,62176344194452)⟩⟩
private theorem minor310Cell10Weight31Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (57525263/400000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (144493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (144493/150000:ℚ))
  have h0 : (((57525263/400000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (144493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight31Corner3 : MinorBoxPowers := ⟨⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(13682250991204,13687716518283),(13682250991204,13687716518283)⟩,⟨(8890525791369,8891856063993),(8890525791369,8891856063993)⟩,⟨(12556424622788,12566458232874),(12556424622788,12566458232874)⟩,⟨(87215511473028,87261038402416),(87265115539092,87310680324245)⟩⟩
private theorem minor310Cell10Weight31Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (57525263/400000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (144493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (144493/150000:ℚ))
  have h0 : (((57525263/400000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (144493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight31 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(107093/150000:ℚ), (144493/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (57525263/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(107093/150000:ℚ), (144493/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight31Corner0Sound p hp) (minor310Cell10Weight31Corner1Sound p hp) (minor310Cell10Weight31Corner2Sound p hp) (minor310Cell10Weight31Corner3Sound p hp)


private theorem minor310Cell10Weight32First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (58657/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (58657/150000 : ℝ)
  have h2 : (⟨(58657/150000:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58657/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (524321621501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62224084744043/10000000000000:ℚ), (2494766598027/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) (right:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62224084744043/10000000000000:ℚ), (3930842910761/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70935456608209/10000000000000:ℚ), (7195014863857/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(261178056481/5000000000000:ℚ), (524321621501/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) (right:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1081277153831/5000000000000:ℚ), (2172788799501/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17190666952177/2500000000000:ℚ), (17446898582727/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17190666952177/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight32Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((58657/150000 : ℝ)^p+(179/100 : ℝ)^p) (58657/150000 : ℝ) := by
  let v0 : ℝ := (58657/150000 : ℝ)
  have h0 : (⟨(58657/150000:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58657/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(261178056481/5000000000000:ℚ), (524321621501/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) (right:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(62224084744043/10000000000000:ℚ), (2494766598027/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) (right:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12549288171401/2000000000000:ℚ), (3930842910761/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14306188515397/2000000000000:ℚ), (7195014863857/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1081277153831/5000000000000:ℚ), (2172788799501/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17339538444371/2500000000000:ℚ), (17446898582727/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17339538444371/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight32Data : MinorBoxPowers := ⟨⟨(522356112962,524321621501),(522356112962,524321621501)⟩,⟨(522356112962,524321621501),(522356112962,524321621501)⟩,⟨(62224084744043,62369164950675),(62224084744043,62369164950675)⟩,⟨(1166860691748,1175658481258),(1166860691748,1175658481258)⟩,⟨(222445301553935,222611636823081),(223326969885201,223494177454798)⟩⟩

private theorem minor310Cell10Weight32 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(52851577/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight32First p hp y hy)
  have boundY : minorWeight p (58657/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (58657/150000 : ℝ) (58657/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (58657/150000 : ℝ) y,minorWeight_swap p (58657/150000 : ℝ) (58657/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(58657/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (58657/150000:ℚ)) (RatInterval.point_contains (58657/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell10Weight32Data.range (RatInterval.point (58657/150000:ℚ)) (RatInterval.point (58657/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((52851577/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight33First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (58657/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (58657/150000 : ℝ)
  have h2 : (⟨(58657/150000:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58657/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(62224084744043/10000000000000:ℚ), (60497762522841/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) (right:=powerIntervalFromScaled (221/100:ℚ) (120612338911339,120995525045682)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62224084744043/10000000000000:ℚ), (30248881261421/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(70935456608209/10000000000000:ℚ), (138418880652263/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(261178056481/5000000000000:ℚ), (524321621501/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) (right:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1081277153831/5000000000000:ℚ), (2172788799501/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(17190666952177/2500000000000:ℚ), (136256326344601/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (17190666952177/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight33Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((58657/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (58657/150000 : ℝ)
  have h0 : (⟨(58657/150000:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58657/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(261178056481/5000000000000:ℚ), (524321621501/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) (right:=powerIntervalFromScaled (58657/150000:ℚ) (522356112962,524321621501)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(261178056481/5000000000000:ℚ), (524321621503/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(74435746097/1250000000000:ℚ), (119964787/2000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(62224084744043/10000000000000:ℚ), (2494766598027/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) (right:=powerIntervalFromScaled (179/100:ℚ) (62224084744043,62369164950675)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(128803855420169/5000000000000:ℚ), (129228909777799/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-128931166793411/5000000000000:ℚ), (-128503943452669/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-128503943452669/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight33Data : MinorBoxPowers := ⟨⟨(522356112962,524321621501),(522356112962,524321621501)⟩,⟨(62224084744043,62369164950675),(62224084744043,62369164950675)⟩,⟨(0,2),(0,2)⟩,⟨(6649260877267,6658755153762),(6649260877267,6658755153762)⟩,⟨(219365803214811,219529098341139),(220230936600845,220395084757365)⟩⟩

private theorem minor310Cell10Weight33 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(75886431/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (58657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight33First p hp y hy)
  have boundY : minorWeight p (58657/150000 : ℝ) y (0 : ℝ)≤minorWeight p (58657/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (58657/150000 : ℝ) y,minorWeight_swap p (58657/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(58657/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (58657/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight33Data.range (RatInterval.point (58657/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((75886431/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight34Corner0 : MinorBoxPowers := ⟨⟨(5497483540686,5501669758364),(5497483540686,5501669758364)⟩,⟨(5497483540686,5501669758364),(5497483540686,5501669758364)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(6470057009607,6479914384957),(6470057009607,6479914384957)⟩,⟨(132161885711723,132244118930325),(132475611614390,132558115770130)⟩⟩
private theorem minor310Cell10Weight34Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (416159261/10000000000 : ℝ)≤minorWeight p (124007/150000 : ℝ) (124007/150000 : ℝ) (224407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (124007/150000:ℚ))
    (RatInterval.point_contains (124007/150000:ℚ)) (RatInterval.point_contains (224407/150000:ℚ))
  have h0 : (((416159261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight34Corner0.range
    (RatInterval.point (124007/150000:ℚ)) (RatInterval.point (124007/150000:ℚ))
    (RatInterval.point (224407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight34Corner1 : MinorBoxPowers := ⟨⟨(5497483540686,5501669758364),(5497483540686,5501669758364)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(12741545061054,12752381447361),(12741545061054,12752381447361)⟩,⟨(305121311543615,305372721685218),(305917668013951,306169926625656)⟩⟩
private theorem minor310Cell10Weight34Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (416159261/10000000000 : ℝ)≤minorWeight p (124007/150000 : ℝ) (224407/150000 : ℝ) (224407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (124007/150000:ℚ))
    (RatInterval.point_contains (224407/150000:ℚ)) (RatInterval.point_contains (224407/150000:ℚ))
  have h0 : (((416159261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight34Corner1.range
    (RatInterval.point (124007/150000:ℚ)) (RatInterval.point (224407/150000:ℚ))
    (RatInterval.point (224407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight34Corner2 : MinorBoxPowers := ⟨⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(5497483540686,5501669758364),(5497483540686,5501669758364)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(12741545061054,12752381447361),(12741545061054,12752381447361)⟩,⟨(305121311543615,305372721685218),(305917668013951,306169926625656)⟩⟩
private theorem minor310Cell10Weight34Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (416159261/10000000000 : ℝ)≤minorWeight p (224407/150000 : ℝ) (124007/150000 : ℝ) (224407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (224407/150000:ℚ))
    (RatInterval.point_contains (124007/150000:ℚ)) (RatInterval.point_contains (224407/150000:ℚ))
  have h0 : (((416159261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight34Corner2.range
    (RatInterval.point (224407/150000:ℚ)) (RatInterval.point (124007/150000:ℚ))
    (RatInterval.point (224407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight34Corner3 : MinorBoxPowers := ⟨⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(35426458752637,35483587571325),(35426458752637,35483587571325)⟩,⟨(25053875853643,25134744923800),(25053875853643,25134744923800)⟩,⟨(532112435867111,532622250436934),(533556125144907,534067671582607)⟩⟩
private theorem minor310Cell10Weight34Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (416159261/10000000000 : ℝ)≤minorWeight p (224407/150000 : ℝ) (224407/150000 : ℝ) (224407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (224407/150000:ℚ))
    (RatInterval.point_contains (224407/150000:ℚ)) (RatInterval.point_contains (224407/150000:ℚ))
  have h0 : (((416159261/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight34Corner3.range
    (RatInterval.point (224407/150000:ℚ)) (RatInterval.point (224407/150000:ℚ))
    (RatInterval.point (224407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight34 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(124007/150000:ℚ), (224407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(124007/150000:ℚ), (224407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(124007/150000:ℚ), (224407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (416159261/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(124007/150000:ℚ), (224407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight34Corner0Sound p hp) (minor310Cell10Weight34Corner1Sound p hp) (minor310Cell10Weight34Corner2Sound p hp) (minor310Cell10Weight34Corner3Sound p hp)


private def minor310Cell10Weight35Corner0 : MinorBoxPowers := ⟨⟨(3218735710978,3223381232362),(3218735710978,3223381232362)⟩,⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(5719403986091,5730588152524),(5719403986091,5730588152524)⟩,⟨(44145559656728,44161357855932),(44190198950753,44206023890385)⟩⟩
private theorem minor310Cell10Weight35Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (8419197/78125000 : ℝ)≤minorWeight p (104593/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (104593/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((8419197/78125000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight35Corner0.range
    (RatInterval.point (104593/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight35Corner1 : MinorBoxPowers := ⟨⟨(3218735710978,3223381232362),(3218735710978,3223381232362)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(7536470694052,7543927346490),(7536470694052,7543927346490)⟩,⟨(69836044565826,69868757836976),(69901080214257,69933839635610)⟩⟩
private theorem minor310Cell10Weight35Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (8419197/78125000 : ℝ)≤minorWeight p (104593/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (104593/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((8419197/78125000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight35Corner1.range
    (RatInterval.point (104593/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight35Corner2 : MinorBoxPowers := ⟨⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(8441646236686,8446647998703),(8441646236686,8446647998703)⟩,⟨(64670310573501,64699405995916),(64708492022594,64737613830019)⟩⟩
private theorem minor310Cell10Weight35Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (8419197/78125000 : ℝ)≤minorWeight p (146993/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (146993/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((8419197/78125000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight35Corner2.range
    (RatInterval.point (146993/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight35Corner3 : MinorBoxPowers := ⟨⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(11119434363034,11123575048567),(11119434363034,11123575048567)⟩,⟨(94101695922854,94152541525887),(94158871919963,94209762205395)⟩⟩
private theorem minor310Cell10Weight35Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (8419197/78125000 : ℝ)≤minorWeight p (146993/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (146993/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((8419197/78125000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight35Corner3.range
    (RatInterval.point (146993/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight35 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(104593/150000:ℚ), (146993/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (8419197/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight35Corner0Sound p hp) (minor310Cell10Weight35Corner1Sound p hp) (minor310Cell10Weight35Corner2Sound p hp) (minor310Cell10Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell10Weight36Corner0 : MinorBoxPowers := ⟨⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(7464081174682,7471718348457),(7464081174682,7471718348457)⟩,⟨(39877167435814,39890460683611),(39899568346831,39912874463102)⟩⟩
private theorem minor310Cell10Weight36Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (343606359/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (146993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (146993/150000:ℚ))
  have h0 : (((343606359/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (146993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight36Corner1 : MinorBoxPowers := ⟨⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(9835435504787,9836006160967),(9835435504787,9836006160967)⟩,⟨(64670310573501,64699405995916),(64708492022594,64737613830019)⟩⟩
private theorem minor310Cell10Weight36Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (343606359/2500000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (146993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (146993/150000:ℚ))
  have h0 : (((343606359/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (146993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight36Corner2 : MinorBoxPowers := ⟨⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(6690422144468,6693844056144),(6690422144468,6693844056144)⟩,⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(9835435504787,9836006160967),(9835435504787,9836006160967)⟩,⟨(64670310573501,64699405995916),(64708492022594,64737613830019)⟩⟩
private theorem minor310Cell10Weight36Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (343606359/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (146993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (146993/150000:ℚ))
  have h0 : (((343606359/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (146993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight36Corner3 : MinorBoxPowers := ⟨⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(14273963805593,14280435870636),(14273963805593,14280435870636)⟩,⟨(9383173793810,9383933873965),(9383173793810,9383933873965)⟩,⟨(12948429355417,12960174106489),(12948429355417,12960174106489)⟩,⟨(94101695922854,94152541525887),(94158871919963,94209762205395)⟩⟩
private theorem minor310Cell10Weight36Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (343606359/2500000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (146993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (146993/150000:ℚ))
  have h0 : (((343606359/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (146993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight36 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(104593/150000:ℚ), (146993/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (343606359/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(104593/150000:ℚ), (146993/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight36Corner0Sound p hp) (minor310Cell10Weight36Corner1Sound p hp) (minor310Cell10Weight36Corner2Sound p hp) (minor310Cell10Weight36Corner3Sound p hp)


private theorem minor310Cell10Weight37First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (63407/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (63407/150000 : ℝ)
  have h2 : (⟨(63407/150000:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63407/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (669551939733/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(59007848082747/10000000000000:ℚ), (11828286172733/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) (right:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59007848082747/10000000000000:ℚ), (29905491401699/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67268946814331/10000000000000:ℚ), (4276485270443/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(667249806233/10000000000000:ℚ), (669551939733/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) (right:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(690603549451/2500000000000:ℚ), (1387311619127/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64494323576077/10000000000000:ℚ), (16415337532321/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64494323576077/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight37Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((63407/150000 : ℝ)^p+(44/25 : ℝ)^p) (63407/150000 : ℝ) := by
  let v0 : ℝ := (63407/150000 : ℝ)
  have h0 : (⟨(63407/150000:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63407/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(667249806233/10000000000000:ℚ), (669551939733/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) (right:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(59007848082747/10000000000000:ℚ), (11828286172733/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) (right:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2983754894449/500000000000:ℚ), (29905491401699/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(68029611593437/10000000000000:ℚ), (4276485270443/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(690603549451/2500000000000:ℚ), (1387311619127/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(65254988355183/10000000000000:ℚ), (16415337532321/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (65254988355183/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight37Data : MinorBoxPowers := ⟨⟨(667249806233,669551939733),(667249806233,669551939733)⟩,⟨(667249806233,669551939733),(667249806233,669551939733)⟩,⟨(59007848082747,59141430863665),(59007848082747,59141430863665)⟩,⟨(1394418467850,1404057062615),(1394418467850,1404057062615)⟩,⟨(205418053099792,205567711520770),(206209691248210,206360117680316)⟩⟩

private theorem minor310Cell10Weight37 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(68351201/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight37First p hp y hy)
  have boundY : minorWeight p (63407/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (63407/150000 : ℝ) (63407/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (63407/150000 : ℝ) y,minorWeight_swap p (63407/150000 : ℝ) (63407/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(63407/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (63407/150000:ℚ)) (RatInterval.point_contains (63407/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell10Weight37Data.range (RatInterval.point (63407/150000:ℚ)) (RatInterval.point (63407/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((68351201/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight38First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (63407/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (63407/150000 : ℝ)
  have h2 : (⟨(63407/150000:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63407/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(59007848082747/10000000000000:ℚ), (31558748929027/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) (right:=powerIntervalFromScaled (56/25:ℚ) (125828429929779,126234995716108)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(59007848082747/10000000000000:ℚ), (12623499571611/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(67268946814331/10000000000000:ℚ), (14441283509923/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(667249806233/10000000000000:ℚ), (669551939733/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) (right:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(690603549451/2500000000000:ℚ), (1387311619127/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(64494323576077/10000000000000:ℚ), (70825210450713/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (64494323576077/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight38Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((63407/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (63407/150000 : ℝ)
  have h0 : (⟨(63407/150000:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (63407/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(667249806233/10000000000000:ℚ), (669551939733/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) (right:=powerIntervalFromScaled (63407/150000:ℚ) (667249806233,669551939733)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(667249806233/10000000000000:ℚ), (133910387947/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(152132955821/2000000000000:ℚ), (765967419057/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(59007848082747/10000000000000:ℚ), (11828286172733/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) (right:=powerIntervalFromScaled (44/25:ℚ) (59007848082747,59141430863665)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(61073122765643/2500000000000:ℚ), (61270522374757/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-244321424719923/10000000000000:ℚ), (-48705304728703/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-48705304728703/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight38Data : MinorBoxPowers := ⟨⟨(667249806233,669551939733),(667249806233,669551939733)⟩,⟨(59007848082747,59141430863665),(59007848082747,59141430863665)⟩,⟨(0,2),(0,2)⟩,⟨(7129565363754,7138004551038),(7129565363754,7138004551038)⟩,⟨(201612939271345,201758916464281),(202385508770578,202532231989033)⟩⟩

private theorem minor310Cell10Weight38 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(354044963/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (63407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight38First p hp y hy)
  have boundY : minorWeight p (63407/150000 : ℝ) y (0 : ℝ)≤minorWeight p (63407/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (63407/150000 : ℝ) y,minorWeight_swap p (63407/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(63407/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (63407/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight38Data.range (RatInterval.point (63407/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((354044963/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight39Corner0 : MinorBoxPowers := ⟨⟨(4579595503884,4584148079403),(4579595503884,4584148079403)⟩,⟨(4579595503884,4584148079403),(4579595503884,4584148079403)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(5664634580951,5675902604489),(5664634580951,5675902604489)⟩,⟨(140653412834032,140743041424073),(141030779476472,141120739645791)⟩⟩
private theorem minor310Cell10Weight39Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (353237367/10000000000 : ℝ)≤minorWeight p (117007/150000 : ℝ) (117007/150000 : ℝ) (231407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (117007/150000:ℚ))
    (RatInterval.point_contains (117007/150000:ℚ)) (RatInterval.point_contains (231407/150000:ℚ))
  have h0 : (((353237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight39Corner0.range
    (RatInterval.point (117007/150000:ℚ)) (RatInterval.point (117007/150000:ℚ))
    (RatInterval.point (231407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight39Corner1 : MinorBoxPowers := ⟨⟨(4579595503884,4584148079403),(4579595503884,4584148079403)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(12349877021550,12359026295075),(12349877021550,12359026295075)⟩,⟨(348327435537237,348625570972965),(349320552810480,349619778107697)⟩⟩
private theorem minor310Cell10Weight39Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (353237367/10000000000 : ℝ)≤minorWeight p (117007/150000 : ℝ) (231407/150000 : ℝ) (231407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (117007/150000:ℚ))
    (RatInterval.point_contains (231407/150000:ℚ)) (RatInterval.point_contains (231407/150000:ℚ))
  have h0 : (((353237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight39Corner1.range
    (RatInterval.point (117007/150000:ℚ)) (RatInterval.point (231407/150000:ℚ))
    (RatInterval.point (231407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight39Corner2 : MinorBoxPowers := ⟨⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(4579595503884,4584148079403),(4579595503884,4584148079403)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(12349877021550,12359026295075),(12349877021550,12359026295075)⟩,⟨(348327435537237,348625570972965),(349320552810480,349619778107697)⟩⟩
private theorem minor310Cell10Weight39Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (353237367/10000000000 : ℝ)≤minorWeight p (231407/150000 : ℝ) (117007/150000 : ℝ) (231407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (231407/150000:ℚ))
    (RatInterval.point_contains (117007/150000:ℚ)) (RatInterval.point_contains (231407/150000:ℚ))
  have h0 : (((353237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight39Corner2.range
    (RatInterval.point (231407/150000:ℚ)) (RatInterval.point (117007/150000:ℚ))
    (RatInterval.point (231407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight39Corner3 : MinorBoxPowers := ⟨⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(39013564504865,39081279397928),(39013564504865,39081279397928)⟩,⟨(26871402325834,26964763354011),(26871402325834,26964763354011)⟩,⟨(625805096630462,626429157951597),(627632644150868,628258969373868)⟩⟩
private theorem minor310Cell10Weight39Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (353237367/10000000000 : ℝ)≤minorWeight p (231407/150000 : ℝ) (231407/150000 : ℝ) (231407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (231407/150000:ℚ))
    (RatInterval.point_contains (231407/150000:ℚ)) (RatInterval.point_contains (231407/150000:ℚ))
  have h0 : (((353237367/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight39Corner3.range
    (RatInterval.point (231407/150000:ℚ)) (RatInterval.point (231407/150000:ℚ))
    (RatInterval.point (231407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight39 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(117007/150000:ℚ), (231407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(117007/150000:ℚ), (231407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(117007/150000:ℚ), (231407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (353237367/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(117007/150000:ℚ), (231407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight39Corner0Sound p hp) (minor310Cell10Weight39Corner1Sound p hp) (minor310Cell10Weight39Corner2Sound p hp) (minor310Cell10Weight39Corner3Sound p hp)


private def minor310Cell10Weight40Corner0 : MinorBoxPowers := ⟨⟨(2982994123466,2987588499402),(2982994123466,2987588499402)⟩,⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(5454932882282,5466504728754),(5454932882282,5466504728754)⟩,⟨(44210465952534,44226303036366),(44259044647862,44274910849676)⟩⟩
private theorem minor310Cell10Weight40Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1011104273/10000000000 : ℝ)≤minorWeight p (34031/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34031/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1011104273/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight40Corner0.range
    (RatInterval.point (34031/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight40Corner1 : MinorBoxPowers := ⟨⟨(2982994123466,2987588499402),(2982994123466,2987588499402)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(7443175343033,7450864196064),(7443175343033,7450864196064)⟩,⟨(73504653052715,73539992046500),(73578927288428,73614319905912)⟩⟩
private theorem minor310Cell10Weight40Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1011104273/10000000000 : ℝ)≤minorWeight p (34031/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34031/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1011104273/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight40Corner1.range
    (RatInterval.point (34031/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight40Corner2 : MinorBoxPowers := ⟨⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(8438481203724,8443492161464),(8438481203724,8443492161464)⟩,⟨(67445326356867,67476353391245),(67486709872986,67517765924509)⟩⟩
private theorem minor310Cell10Weight40Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1011104273/10000000000 : ℝ)≤minorWeight p (49831/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (49831/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1011104273/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight40Corner2.range
    (RatInterval.point (49831/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight40Corner3 : MinorBoxPowers := ⟨⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(11508508005978,11514182957637),(11508508005978,11514182957637)⟩,⟨(101424997376630,101481632522892),(101490435227788,101547122695925)⟩⟩
private theorem minor310Cell10Weight40Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1011104273/10000000000 : ℝ)≤minorWeight p (49831/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (49831/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((1011104273/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight40Corner3.range
    (RatInterval.point (49831/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight40 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34031/50000:ℚ), (49831/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1011104273/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight40Corner0Sound p hp) (minor310Cell10Weight40Corner1Sound p hp) (minor310Cell10Weight40Corner2Sound p hp) (minor310Cell10Weight40Corner3Sound p hp)


private def minor310Cell10Weight41Corner0 : MinorBoxPowers := ⟨⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(7176172238886,7184502909957),(7176172238886,7184502909957)⟩,⟨(39309922310656,39322890713376),(39331859783877,39344840713059)⟩⟩
private theorem minor310Cell10Weight41Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (328596513/2500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (49831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49831/50000:ℚ))
  have h0 : (((328596513/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight41Corner1 : MinorBoxPowers := ⟨⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(9791781020684,9792501452846),(9791781020684,9792501452846)⟩,⟨(67445326356867,67476353391245),(67486709872986,67517765924509)⟩⟩
private theorem minor310Cell10Weight41Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (328596513/2500000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (49831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49831/50000:ℚ))
  have h0 : (((328596513/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight41Corner2 : MinorBoxPowers := ⟨⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(6338385389998,6342063373642),(6338385389998,6342063373642)⟩,⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(9791781020684,9792501452846),(9791781020684,9792501452846)⟩,⟨(67445326356867,67476353391245),(67486709872986,67517765924509)⟩⟩
private theorem minor310Cell10Weight41Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (328596513/2500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (49831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49831/50000:ℚ))
  have h0 : (((328596513/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight41Corner3 : MinorBoxPowers := ⟨⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(14882880861135,14890421405362),(14882880861135,14890421405362)⟩,⟨(9894117348095,9894251344051),(9894117348095,9894251344051)⟩,⟨(13347212174007,13360740568280),(13347212174007,13360740568280)⟩,⟨(101424997376630,101481632522892),(101490435227788,101547122695925)⟩⟩
private theorem minor310Cell10Weight41Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (328596513/2500000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (49831/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49831/50000:ℚ))
  have h0 : (((328596513/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49831/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight41 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34031/50000:ℚ), (49831/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (328596513/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34031/50000:ℚ), (49831/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight41Corner0Sound p hp) (minor310Cell10Weight41Corner1Sound p hp) (minor310Cell10Weight41Corner2Sound p hp) (minor310Cell10Weight41Corner3Sound p hp)


private theorem minor310Cell10Weight42First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (22719/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (22719/50000 : ℝ)
  have h2 : (⟨(22719/50000:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22719/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (840032929089/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55906816613019/10000000000000:ℚ), (56029525975393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) (right:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55906816613019/10000000000000:ℚ), (28434779452241/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63733770938841/10000000000000:ℚ), (8132346923341/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(104673320301/1250000000000:ℚ), (840032929089/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) (right:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3466780368369/10000000000000:ℚ), (696219291629/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7531584310087/1250000000000:ℚ), (61591995018359/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7531584310087/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight42Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22719/50000 : ℝ)^p+(173/100 : ℝ)^p) (22719/50000 : ℝ) := by
  let v0 : ℝ := (22719/50000 : ℝ)
  have h0 : (⟨(22719/50000:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22719/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(104673320301/1250000000000:ℚ), (840032929089/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) (right:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55906816613019/10000000000000:ℚ), (56029525975393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) (right:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56744203175427/10000000000000:ℚ), (28434779452241/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(32344195809993/5000000000000:ℚ), (8132346923341/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3466780368369/10000000000000:ℚ), (696219291629/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(61207295161841/10000000000000:ℚ), (61591995018359/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (61207295161841/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight42Data : MinorBoxPowers := ⟨⟨(837386562408,840032929089),(837386562408,840032929089)⟩,⟨(837386562408,840032929089),(837386562408,840032929089)⟩,⟨(55906816613019,56029525975393),(55906816613019,56029525975393)⟩,⟨(1645035013622,1655448948937),(1645035013622,1655448948937)⟩,⟨(189862305651628,189997025607406),(190572545825703,190707941324557)⟩⟩

private theorem minor310Cell10Weight42 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(87192081/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight42First p hp y hy)
  have boundY : minorWeight p (22719/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (22719/50000 : ℝ) (22719/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (22719/50000 : ℝ) y,minorWeight_swap p (22719/50000 : ℝ) (22719/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22719/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (22719/50000:ℚ)) (RatInterval.point_contains (22719/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell10Weight42Data.range (RatInterval.point (22719/50000:ℚ)) (RatInterval.point (22719/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((87192081/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight43First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (22719/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (22719/50000 : ℝ)
  have h2 : (⟨(22719/50000:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22719/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55906816613019/10000000000000:ℚ), (131627094533027/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) (right:=powerIntervalFromScaled (227/100:ℚ) (131196180478942,131627094533027)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55906816613019/10000000000000:ℚ), (131627094533029/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(63733770938841/10000000000000:ℚ), (75290698072893/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(104673320301/1250000000000:ℚ), (840032929089/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) (right:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3466780368369/10000000000000:ℚ), (696219291629/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7531584310087/1250000000000:ℚ), (147114615777417/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7531584310087/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight43Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22719/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (22719/50000 : ℝ)
  have h0 : (⟨(22719/50000:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22719/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(104673320301/1250000000000:ℚ), (840032929089/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) (right:=powerIntervalFromScaled (22719/50000:ℚ) (837386562408,840032929089)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(104673320301/1250000000000:ℚ), (840032929091/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(190924136229/2000000000000:ℚ), (960997670881/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55906816613019/10000000000000:ℚ), (56029525975393/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) (right:=powerIntervalFromScaled (173/100:ℚ) (55906816613019,56029525975393)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(115727110388949/5000000000000:ℚ), (232186355642029/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-57807933740221/2500000000000:ℚ), (-230493223107017/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-230493223107017/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight43Data : MinorBoxPowers := ⟨⟨(837386562408,840032929089),(837386562408,840032929089)⟩,⟨(55906816613019,56029525975393),(55906816613019,56029525975393)⟩,⟨(0,2),(0,2)⟩,⟨(7592981032975,7600295076083),(7592981032975,7600295076083)⟩,⟨(185242491922775,185372833503793),(185931135195806,186062127684723)⟩⟩

private theorem minor310Cell10Weight43 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(51286121/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22719/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight43First p hp y hy)
  have boundY : minorWeight p (22719/50000 : ℝ) y (0 : ℝ)≤minorWeight p (22719/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (22719/50000 : ℝ) y,minorWeight_swap p (22719/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(22719/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (22719/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight43Data.range (RatInterval.point (22719/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((51286121/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight44Corner0 : MinorBoxPowers := ⟨⟨(3772198789626,3776880596619),(3772198789626,3776880596619)⟩,⟨(3772198789626,3776880596619),(3772198789626,3776880596619)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(4918955505824,4931173256255),(4918955505824,4931173256255)⟩,⟨(151683749099909,151783167792263),(152133732667477,152233554953946)⟩⟩
private theorem minor310Cell10Weight44Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (2978637/100000000 : ℝ)≤minorWeight p (36669/50000 : ℝ) (36669/50000 : ℝ) (79469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36669/50000:ℚ))
    (RatInterval.point_contains (36669/50000:ℚ)) (RatInterval.point_contains (79469/50000:ℚ))
  have h0 : (((2978637/100000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight44Corner0.range
    (RatInterval.point (36669/50000:ℚ)) (RatInterval.point (36669/50000:ℚ))
    (RatInterval.point (79469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight44Corner1 : MinorBoxPowers := ⟨⟨(3772198789626,3776880596619),(3772198789626,3776880596619)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(11908985287621,11916287862707),(11908985287621,11916287862707)⟩,⟨(398232482134690,398586190865407),(399458152595428,399813246015903)⟩⟩
private theorem minor310Cell10Weight44Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (2978637/100000000 : ℝ)≤minorWeight p (36669/50000 : ℝ) (79469/50000 : ℝ) (79469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36669/50000:ℚ))
    (RatInterval.point_contains (79469/50000:ℚ)) (RatInterval.point_contains (79469/50000:ℚ))
  have h0 : (((2978637/100000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight44Corner1.range
    (RatInterval.point (36669/50000:ℚ)) (RatInterval.point (79469/50000:ℚ))
    (RatInterval.point (79469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight44Corner2 : MinorBoxPowers := ⟨⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(3772198789626,3776880596619),(3772198789626,3776880596619)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(11908985287621,11916287862707),(11908985287621,11916287862707)⟩,⟨(398232482134690,398586190865407),(399458152595428,399813246015903)⟩⟩
private theorem minor310Cell10Weight44Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (2978637/100000000 : ℝ)≤minorWeight p (79469/50000 : ℝ) (36669/50000 : ℝ) (79469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79469/50000:ℚ))
    (RatInterval.point_contains (36669/50000:ℚ)) (RatInterval.point_contains (79469/50000:ℚ))
  have h0 : (((2978637/100000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight44Corner2.range
    (RatInterval.point (79469/50000:ℚ)) (RatInterval.point (36669/50000:ℚ))
    (RatInterval.point (79469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight44Corner3 : MinorBoxPowers := ⟨⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(42840557655576,42920030941685),(42840557655576,42920030941685)⟩,⟨(28760687003027,28867493568241),(28760687003027,28867493568241)⟩,⟨(732445900022370,733204103943467),(734732131925346,735493254797426)⟩⟩
private theorem minor310Cell10Weight44Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (2978637/100000000 : ℝ)≤minorWeight p (79469/50000 : ℝ) (79469/50000 : ℝ) (79469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79469/50000:ℚ))
    (RatInterval.point_contains (79469/50000:ℚ)) (RatInterval.point_contains (79469/50000:ℚ))
  have h0 : (((2978637/100000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight44Corner3.range
    (RatInterval.point (79469/50000:ℚ)) (RatInterval.point (79469/50000:ℚ))
    (RatInterval.point (79469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight44 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36669/50000:ℚ), (79469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36669/50000:ℚ), (79469/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36669/50000:ℚ), (79469/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2978637/100000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36669/50000:ℚ), (79469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight44Corner0Sound p hp) (minor310Cell10Weight44Corner1Sound p hp) (minor310Cell10Weight44Corner2Sound p hp) (minor310Cell10Weight44Corner3Sound p hp)


private def minor310Cell10Weight45Corner0 : MinorBoxPowers := ⟨⟨(2759309872335,2763833805552),(2759309872335,2763833805552)⟩,⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(5197333850596,5209240263737),(5197333850596,5209240263737)⟩,⟨(44405709403439,44421663593780),(44458330776011,44474316563960)⟩⟩
private theorem minor310Cell10Weight45Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (236759317/2500000000 : ℝ)≤minorWeight p (99593/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (99593/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236759317/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight45Corner0.range
    (RatInterval.point (99593/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight45Corner1 : MinorBoxPowers := ⟨⟨(2759309872335,2763833805552),(2759309872335,2763833805552)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(7344524653290,7352454597878),(7344524653290,7352454597878)⟩,⟨(77430069440905,77468266822128),(77514387211390,77552646526030)⟩⟩
private theorem minor310Cell10Weight45Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (236759317/2500000000 : ℝ)≤minorWeight p (99593/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (99593/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236759317/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight45Corner1.range
    (RatInterval.point (99593/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight45Corner2 : MinorBoxPowers := ⟨⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(8429717765062,8434754162597),(8429717765062,8434754162597)⟩,⟨(70446931707125,70480079046130),(70495626725767,70528808720293)⟩⟩
private theorem minor310Cell10Weight45Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (236759317/2500000000 : ℝ)≤minorWeight p (151993/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (151993/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236759317/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight45Corner2.range
    (RatInterval.point (151993/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight45Corner3 : MinorBoxPowers := ⟨⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(11905027198776,11912313452537),(11905027198776,11912313452537)⟩,⟨(109204071247962,109266995840161),(109283380848464,109346370268064)⟩⟩
private theorem minor310Cell10Weight45Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (236759317/2500000000 : ℝ)≤minorWeight p (151993/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (151993/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((236759317/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight45Corner3.range
    (RatInterval.point (151993/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight45 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(99593/150000:ℚ), (151993/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (236759317/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight45Corner0Sound p hp) (minor310Cell10Weight45Corner1Sound p hp) (minor310Cell10Weight45Corner2Sound p hp) (minor310Cell10Weight45Corner3Sound p hp)


private def minor310Cell10Weight46Corner0 : MinorBoxPowers := ⟨⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(6894622654268,6903592537656),(6894622654268,6903592537656)⟩,⟨(38873577047291,38886296909000),(38897931380321,38910665083196)⟩⟩
private theorem minor310Cell10Weight46Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (157215991/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (151993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (151993/150000:ℚ))
  have h0 : (((157215991/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (151993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight46Corner1 : MinorBoxPowers := ⟨⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(9743019693374,9743906620839),(9743019693374,9743906620839)⟩,⟨(70446931707125,70480079046130),(70495626725767,70528808720293)⟩⟩
private theorem minor310Cell10Weight46Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (157215991/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (151993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (151993/150000:ℚ))
  have h0 : (((157215991/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (151993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight46Corner2 : MinorBoxPowers := ⟨⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(5999196710326,6003097910338),(5999196710326,6003097910338)⟩,⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(9743019693374,9743906620839),(9743019693374,9743906620839)⟩,⟨(70446931707125,70480079046130),(70495626725767,70528808720293)⟩⟩
private theorem minor310Cell10Weight46Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (157215991/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (151993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (151993/150000:ℚ))
  have h0 : (((157215991/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (151993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight46Corner3 : MinorBoxPowers := ⟨⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(15509265073945,15517937918036),(15509265073945,15517937918036)⟩,⟨(10423162533764,10423712856799),(10423162533764,10423712856799)⟩,⟨(13752798375301,13768183917467),(13752798375301,13768183917467)⟩,⟨(109204071247962,109266995840161),(109283380848464,109346370268064)⟩⟩
private theorem minor310Cell10Weight46Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (157215991/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (151993/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (151993/150000:ℚ))
  have h0 : (((157215991/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (151993/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight46 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(99593/150000:ℚ), (151993/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (157215991/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(99593/150000:ℚ), (151993/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight46Corner0Sound p hp) (minor310Cell10Weight46Corner1Sound p hp) (minor310Cell10Weight46Corner2Sound p hp) (minor310Cell10Weight46Corner3Sound p hp)


private theorem minor310Cell10Weight47First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (72907/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (72907/150000 : ℝ)
  have h2 : (⟨(72907/150000:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72907/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (207586362319/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1653711074627/312500000000:ℚ), (2121247776717/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) (right:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1653711074627/312500000000:ℚ), (675864077869/125000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7540922500299/1250000000000:ℚ), (61855080406571/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1034940863041/10000000000000:ℚ), (207586362319/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) (right:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4284655172989/10000000000000:ℚ), (17204757709/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28013095287571/5000000000000:ℚ), (28785212616791/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28013095287571/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight47Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((72907/150000 : ℝ)^p+(17/10 : ℝ)^p) (72907/150000 : ℝ) := by
  let v0 : ℝ := (72907/150000 : ℝ)
  have h0 : (⟨(72907/150000:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72907/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1034940863041/10000000000000:ℚ), (207586362319/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) (right:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1653711074627/312500000000:ℚ), (2121247776717/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) (right:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(10790739050221/2000000000000:ℚ), (675864077869/125000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61507212586259/10000000000000:ℚ), (61855080406571/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4284655172989/10000000000000:ℚ), (17204757709/40000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(57206023159009/10000000000000:ℚ), (28785212616791/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (57206023159009/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight47Data : MinorBoxPowers := ⟨⟨(1034940863041,1037931811595),(1034940863041,1037931811595)⟩,⟨(1034940863041,1037931811595),(1034940863041,1037931811595)⟩,⟨(52918754388064,53031194417925),(52918754388064,53031194417925)⟩,⟨(1919195396406,1930304261504),(1919195396406,1930304261504)⟩,⟨(175707451648411,175828845176675),(176344206337729,176466193605692)⟩⟩

private theorem minor310Cell10Weight47 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(109858987/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight47First p hp y hy)
  have boundY : minorWeight p (72907/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (72907/150000 : ℝ) (72907/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (72907/150000 : ℝ) y,minorWeight_swap p (72907/150000 : ℝ) (72907/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(72907/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (72907/150000:ℚ)) (RatInterval.point_contains (72907/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell10Weight47Data.range (RatInterval.point (72907/150000:ℚ)) (RatInterval.point (72907/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((109858987/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell10Weight48First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (72907/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (72907/150000 : ℝ)
  have h2 : (⟨(72907/150000:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72907/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1653711074627/312500000000:ℚ), (137174162214063/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) (right:=powerIntervalFromScaled (23/10:ℚ) (136717908227746,137174162214063)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1653711074627/312500000000:ℚ), (27434832442813/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7540922500299/1250000000000:ℚ), (156927241572891/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1034940863041/10000000000000:ℚ), (207586362319/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) (right:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4284655172989/10000000000000:ℚ), (17204757709/40000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(28013095287571/5000000000000:ℚ), (76321293199951/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (28013095287571/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight48Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((72907/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (72907/150000 : ℝ)
  have h0 : (⟨(72907/150000:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72907/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1034940863041/10000000000000:ℚ), (207586362319/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) (right:=powerIntervalFromScaled (72907/150000:ℚ) (1034940863041,1037931811595)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1034940863041/10000000000000:ℚ), (1037931811597/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(589916291933/5000000000000:ℚ), (1187393992467/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1653711074627/312500000000:ℚ), (2121247776717/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) (right:=powerIntervalFromScaled (17/10:ℚ) (52918754388064,53031194417925)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(27385455395823/1250000000000:ℚ), (109880634833941/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-13661339817751/625000000000:ℚ), (-217896249174117/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-217896249174117/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight48Data : MinorBoxPowers := ⟨⟨(1034940863041,1037931811595),(1034940863041,1037931811595)⟩,⟨(52918754388064,53031194417925),(52918754388064,53031194417925)⟩,⟨(0,2),(0,2)⟩,⟨(8038835887777,8044974189534),(8038835887777,8044974189534)⟩,⟨(170182390654674,170298655944589),(170795074614629,170911906476653)⟩⟩

private theorem minor310Cell10Weight48 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(94545319/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (72907/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight48First p hp y hy)
  have boundY : minorWeight p (72907/150000 : ℝ) y (0 : ℝ)≤minorWeight p (72907/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (72907/150000 : ℝ) y,minorWeight_swap p (72907/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(72907/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (72907/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight48Data.range (RatInterval.point (72907/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((94545319/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight49Corner0 : MinorBoxPowers := ⟨⟨(3067765142810,3072380546356),(3067765142810,3072380546356)⟩,⟨(3067765142810,3072380546356),(3067765142810,3072380546356)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(4231967246465,4244710679347),(4231967246465,4244710679347)⟩,⟨(165423258215658,165535140819862),(165956877113340,166069249500823)⟩⟩
private theorem minor310Cell10Weight49Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (31203843/1250000000 : ℝ)≤minorWeight p (103007/150000 : ℝ) (103007/150000 : ℝ) (245407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (103007/150000:ℚ))
    (RatInterval.point_contains (103007/150000:ℚ)) (RatInterval.point_contains (245407/150000:ℚ))
  have h0 : (((31203843/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight49Corner0.range
    (RatInterval.point (103007/150000:ℚ)) (RatInterval.point (103007/150000:ℚ))
    (RatInterval.point (245407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight49Corner1 : MinorBoxPowers := ⟨⟨(3067765142810,3072380546356),(3067765142810,3072380546356)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(11419606274573,11424926511020),(11419606274573,11424926511020)⟩,⟨(455539278202680,455958657630449),(457038806780367,457459928959562)⟩⟩
private theorem minor310Cell10Weight49Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (31203843/1250000000 : ℝ)≤minorWeight p (103007/150000 : ℝ) (245407/150000 : ℝ) (245407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (103007/150000:ℚ))
    (RatInterval.point_contains (245407/150000:ℚ)) (RatInterval.point_contains (245407/150000:ℚ))
  have h0 : (((31203843/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight49Corner1.range
    (RatInterval.point (103007/150000:ℚ)) (RatInterval.point (245407/150000:ℚ))
    (RatInterval.point (245407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight49Corner2 : MinorBoxPowers := ⟨⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(3067765142810,3072380546356),(3067765142810,3072380546356)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(11419606274573,11424926511020),(11419606274573,11424926511020)⟩,⟨(455539278202680,455958657630449),(457038806780367,457459928959562)⟩⟩
private theorem minor310Cell10Weight49Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (31203843/1250000000 : ℝ)≤minorWeight p (245407/150000 : ℝ) (103007/150000 : ℝ) (245407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (245407/150000:ℚ))
    (RatInterval.point_contains (103007/150000:ℚ)) (RatInterval.point_contains (245407/150000:ℚ))
  have h0 : (((31203843/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight49Corner2.range
    (RatInterval.point (245407/150000:ℚ)) (RatInterval.point (103007/150000:ℚ))
    (RatInterval.point (245407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight49Corner3 : MinorBoxPowers := ⟨⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(46915727840906,47008202074420),(46915727840906,47008202074420)⟩,⟨(30722331229983,30843562386068),(30722331229983,30843562386068)⟩,⟨(853363954182168,854278780550824),(856194253684090,857112798049868)⟩⟩
private theorem minor310Cell10Weight49Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (31203843/1250000000 : ℝ)≤minorWeight p (245407/150000 : ℝ) (245407/150000 : ℝ) (245407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (245407/150000:ℚ))
    (RatInterval.point_contains (245407/150000:ℚ)) (RatInterval.point_contains (245407/150000:ℚ))
  have h0 : (((31203843/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight49Corner3.range
    (RatInterval.point (245407/150000:ℚ)) (RatInterval.point (245407/150000:ℚ))
    (RatInterval.point (245407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight49 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(103007/150000:ℚ), (245407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(103007/150000:ℚ), (245407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(103007/150000:ℚ), (245407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (31203843/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(103007/150000:ℚ), (245407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight49Corner0Sound p hp) (minor310Cell10Weight49Corner1Sound p hp) (minor310Cell10Weight49Corner2Sound p hp) (minor310Cell10Weight49Corner3Sound p hp)


private def minor310Cell10Weight50Corner0 : MinorBoxPowers := ⟨⟨(2547345791932,2551781685103),(2547345791932,2551781685103)⟩,⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(4946567141916,4958756420241),(4946567141916,4958756420241)⟩,⟨(44730974230962,44747123973467),(44787771007250,44803954955092)⟩⟩
private theorem minor310Cell10Weight50Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (221395947/2500000000 : ℝ)≤minorWeight p (97093/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97093/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((221395947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight50Corner0.range
    (RatInterval.point (97093/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight50Corner1 : MinorBoxPowers := ⟨⟨(2547345791932,2551781685103),(2547345791932,2551781685103)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(7240548033622,7248727081492),(7240548033622,7248727081492)⟩,⟨(81623562253310,81664866206156),(81718794054655,81760169169611)⟩⟩
private theorem minor310Cell10Weight50Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (221395947/2500000000 : ℝ)≤minorWeight p (97093/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97093/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((221395947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight50Corner1.range
    (RatInterval.point (97093/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight50Corner2 : MinorBoxPowers := ⟨⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(8415358118883,8420436133027),(8415358118883,8420436133027)⟩,⟨(73686841347789,73722311908095),(73744499497376,73780011717914)⟩⟩
private theorem minor310Cell10Weight50Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (221395947/2500000000 : ℝ)≤minorWeight p (154493/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (154493/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((221395947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight50Corner2.range
    (RatInterval.point (154493/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight50Corner3 : MinorBoxPowers := ⟨⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(12309022315815,12317998104906),(12309022315815,12317998104906)⟩,⟨(117462117687774,117531865125679),(117558144446840,117627972065888)⟩⟩
private theorem minor310Cell10Weight50Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (221395947/2500000000 : ℝ)≤minorWeight p (154493/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (154493/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((221395947/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight50Corner3.range
    (RatInterval.point (154493/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight50 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97093/150000:ℚ), (154493/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (221395947/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight50Corner0Sound p hp) (minor310Cell10Weight50Corner1Sound p hp) (minor310Cell10Weight50Corner2Sound p hp) (minor310Cell10Weight50Corner3Sound p hp)


private def minor310Cell10Weight51Corner0 : MinorBoxPowers := ⟨⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(6619400461645,6628956423190),(6619400461645,6628956423190)⟩,⟨(38566991854364,38579537791579),(38594549114826,38607110661194)⟩⟩
private theorem minor310Cell10Weight51Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (602119239/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (154493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (154493/150000:ℚ))
  have h0 : (((602119239/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (154493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight51Corner1 : MinorBoxPowers := ⟨⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(9689161315568,9690231153657),(9689161315568,9690231153657)⟩,⟨(73686841347789,73722311908095),(73744499497376,73780011717914)⟩⟩
private theorem minor310Cell10Weight51Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (602119239/5000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (154493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (154493/150000:ℚ))
  have h0 : (((602119239/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (154493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight51Corner2 : MinorBoxPowers := ⟨⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(5672601545087,5676694635761),(5672601545087,5676694635761)⟩,⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(9689161315568,9690231153657),(9689161315568,9690231153657)⟩,⟨(73686841347789,73722311908095),(73744499497376,73780011717914)⟩⟩
private theorem minor310Cell10Weight51Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (602119239/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (154493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (154493/150000:ℚ))
  have h0 : (((602119239/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (154493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight51Corner3 : MinorBoxPowers := ⟨⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(16153379847071,16163250708662),(16153379847071,16163250708662)⟩,⟨(10971022332611,10972317581864),(10971022332611,10972317581864)⟩,⟨(14165213016454,14182530206942),(14165213016454,14182530206942)⟩,⟨(117462117687774,117531865125679),(117558144446840,117627972065888)⟩⟩
private theorem minor310Cell10Weight51Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (602119239/5000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (154493/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (154493/150000:ℚ))
  have h0 : (((602119239/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (154493/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight51 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97093/150000:ℚ), (154493/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (602119239/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97093/150000:ℚ), (154493/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight51Corner0Sound p hp) (minor310Cell10Weight51Corner1Sound p hp) (minor310Cell10Weight51Corner2Sound p hp) (minor310Cell10Weight51Corner3Sound p hp)


private theorem minor310Cell10Weight52First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (77657/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (77657/150000 : ℝ)
  have h2 : (⟨(77657/150000:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77657/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1265437089173/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(25020715441649/5000000000000:ℚ), (50144185949951/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) (right:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25020715441649/5000000000000:ℚ), (12852405759781/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57047231206959/10000000000000:ℚ), (29406304378379/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(19720455529/156250000000:ℚ), (1265437089173/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) (right:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5225131896963/10000000000000:ℚ), (5243971297533/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25901629954713/5000000000000:ℚ), (10717495371959/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25901629954713/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight52Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((77657/150000 : ℝ)^p+(167/100 : ℝ)^p) (77657/150000 : ℝ) := by
  let v0 : ℝ := (77657/150000 : ℝ)
  have h0 : (⟨(77657/150000:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77657/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(19720455529/156250000000:ℚ), (1265437089173/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) (right:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(25020715441649/5000000000000:ℚ), (50144185949951/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) (right:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25651770018577/5000000000000:ℚ), (12852405759781/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11697207128471/2000000000000:ℚ), (29406304378379/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5225131896963/10000000000000:ℚ), (5243971297533/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(26621032172411/5000000000000:ℚ), (10717495371959/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (26621032172411/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight52Data : MinorBoxPowers := ⟨⟨(1262109153856,1265437089173),(1262109153856,1265437089173)⟩,⟨(1262109153856,1265437089173),(1262109153856,1265437089173)⟩,⟨(50041430883298,50144185949951),(50041430883298,50144185949951)⟩,⟨(2217361144342,2229070057529),(2217361144342,2229070057529)⟩,⟨(162885012114216,162994570690760),(163455507269728,163565587367926)⟩⟩

private theorem minor310Cell10Weight52 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(27369861/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight52First p hp y hy)
  have boundY : minorWeight p (77657/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (77657/150000 : ℝ) (77657/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (77657/150000 : ℝ) y,minorWeight_swap p (77657/150000 : ℝ) (77657/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(77657/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (77657/150000:ℚ)) (RatInterval.point_contains (77657/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell10Weight52Data.range (RatInterval.point (77657/150000:ℚ)) (RatInterval.point (77657/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((27369861/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight53First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (77657/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (77657/150000 : ℝ)
  have h2 : (⟨(77657/150000:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77657/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(25020715441649/5000000000000:ℚ), (28575708787179/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) (right:=powerIntervalFromScaled (233/100:ℚ) (142395935137501,142878543935895)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25020715441649/5000000000000:ℚ), (142878543935897/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57047231206959/10000000000000:ℚ), (163453054262667/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(19720455529/156250000000:ℚ), (1265437089173/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) (right:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5225131896963/10000000000000:ℚ), (5243971297533/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(25901629954713/5000000000000:ℚ), (19778490295713/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (25901629954713/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight53Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((77657/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (77657/150000 : ℝ)
  have h0 : (⟨(77657/150000:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77657/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19720455529/156250000000:ℚ), (1265437089173/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) (right:=powerIntervalFromScaled (77657/150000:ℚ) (1262109153856,1265437089173)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(19720455529/156250000000:ℚ), (50617483567/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(287760887079/2000000000000:ℚ), (1447660030017/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(25020715441649/5000000000000:ℚ), (50144185949951/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) (right:=powerIntervalFromScaled (167/100:ℚ) (50041430883298,50144185949951)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(207171523856853/10000000000000:ℚ), (207797506576597/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-103179351070601/5000000000000:ℚ), (-51430965956709/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-51430965956709/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight53Data : MinorBoxPowers := ⟨⟨(1262109153856,1265437089173),(1262109153856,1265437089173)⟩,⟨(50041430883298,50144185949951),(50041430883298,50144185949951)⟩,⟨(0,2),(0,2)⟩,⟨(8466537951797,8471467249055),(8466537951797,8471467249055)⟩,⟨(156362676373907,156466307192127),(156906729955564,157010852759971)⟩⟩

private theorem minor310Cell10Weight53 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(541783209/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (77657/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight53First p hp y hy)
  have boundY : minorWeight p (77657/150000 : ℝ) y (0 : ℝ)≤minorWeight p (77657/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (77657/150000 : ℝ) y,minorWeight_swap p (77657/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(77657/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (77657/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight53Data.range (RatInterval.point (77657/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((541783209/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight54Corner0 : MinorBoxPowers := ⟨⟨(2458835057627,2463227644894),(2458835057627,2463227644894)⟩,⟨(2458835057627,2463227644894),(2458835057627,2463227644894)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(3602568378042,3615451495891),(3602568378042,3615451495891)⟩,⟨(182074471947776,182201827095590),(182704925539316,182832873951642)⟩⟩
private theorem minor310Cell10Weight54Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (197041609/10000000000 : ℝ)≤minorWeight p (96007/150000 : ℝ) (96007/150000 : ℝ) (252407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (96007/150000:ℚ))
    (RatInterval.point_contains (96007/150000:ℚ)) (RatInterval.point_contains (252407/150000:ℚ))
  have h0 : (((197041609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight54Corner0.range
    (RatInterval.point (96007/150000:ℚ)) (RatInterval.point (96007/150000:ℚ))
    (RatInterval.point (252407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight54Corner1 : MinorBoxPowers := ⟨⟨(2458835057627,2463227644894),(2458835057627,2463227644894)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(10882603963814,10885834111847),(10882603963814,10885834111847)⟩,⟨(520998555471418,521495069521220),(522819301507605,523317990647130)⟩⟩
private theorem minor310Cell10Weight54Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (197041609/10000000000 : ℝ)≤minorWeight p (96007/150000 : ℝ) (252407/150000 : ℝ) (252407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (96007/150000:ℚ))
    (RatInterval.point_contains (252407/150000:ℚ)) (RatInterval.point_contains (252407/150000:ℚ))
  have h0 : (((197041609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight54Corner1.range
    (RatInterval.point (96007/150000:ℚ)) (RatInterval.point (252407/150000:ℚ))
    (RatInterval.point (252407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight54Corner2 : MinorBoxPowers := ⟨⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(2458835057627,2463227644894),(2458835057627,2463227644894)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(10882603963814,10885834111847),(10882603963814,10885834111847)⟩,⟨(520998555471418,521495069521220),(522819301507605,523317990647130)⟩⟩
private theorem minor310Cell10Weight54Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (197041609/10000000000 : ℝ)≤minorWeight p (252407/150000 : ℝ) (96007/150000 : ℝ) (252407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (252407/150000:ℚ))
    (RatInterval.point_contains (96007/150000:ℚ)) (RatInterval.point_contains (252407/150000:ℚ))
  have h0 : (((197041609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight54Corner2.range
    (RatInterval.point (252407/150000:ℚ)) (RatInterval.point (96007/150000:ℚ))
    (RatInterval.point (252407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight54Corner3 : MinorBoxPowers := ⟨⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(51247398851450,51354188097965),(51247398851450,51354188097965)⟩,⟨(32756923766757,32893583653498),(32756923766757,32893583653498)⟩,⟨(989980369922898,991077114607329),(993451690805997,994553120015635)⟩⟩
private theorem minor310Cell10Weight54Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (197041609/10000000000 : ℝ)≤minorWeight p (252407/150000 : ℝ) (252407/150000 : ℝ) (252407/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (252407/150000:ℚ))
    (RatInterval.point_contains (252407/150000:ℚ)) (RatInterval.point_contains (252407/150000:ℚ))
  have h0 : (((197041609/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight54Corner3.range
    (RatInterval.point (252407/150000:ℚ)) (RatInterval.point (252407/150000:ℚ))
    (RatInterval.point (252407/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight54 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(96007/150000:ℚ), (252407/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(96007/150000:ℚ), (252407/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(96007/150000:ℚ), (252407/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (197041609/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(96007/150000:ℚ), (252407/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight54Corner0Sound p hp) (minor310Cell10Weight54Corner1Sound p hp) (minor310Cell10Weight54Corner2Sound p hp) (minor310Cell10Weight54Corner3Sound p hp)


private def minor310Cell10Weight55Corner0 : MinorBoxPowers := ⟨⟨(2346765933388,2351097849425),(2346765933388,2351097849425)⟩,⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(4702592446274,4715014314286),(4702592446274,4715014314286)⟩,⟨(45186398351461,45202822856372),(45247532784676,45263994257164)⟩⟩
private theorem minor310Cell10Weight55Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (826827801/10000000000 : ℝ)≤minorWeight p (31531/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31531/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((826827801/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight55Corner0.range
    (RatInterval.point (31531/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight55Corner1 : MinorBoxPowers := ⟨⟨(2346765933388,2351097849425),(2346765933388,2351097849425)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(7131277083491,7139712304084),(7131277083491,7139712304084)⟩,⟨(86096795458586,86141470444648),(86203880547486,86248636931783)⟩⟩
private theorem minor310Cell10Weight55Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (826827801/10000000000 : ℝ)≤minorWeight p (31531/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31531/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((826827801/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight55Corner1.range
    (RatInterval.point (31531/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight55Corner2 : MinorBoxPowers := ⟨⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(8395405873894,8400541571073),(8395405873894,8400541571073)⟩,⟨(77176532247832,77214543533408),(77243890681058,77281951387986)⟩⟩
private theorem minor310Cell10Weight55Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (826827801/10000000000 : ℝ)≤minorWeight p (52331/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52331/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((826827801/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight55Corner2.range
    (RatInterval.point (52331/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight55Corner3 : MinorBoxPowers := ⟨⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(12720523421153,12731268167320),(12720523421153,12731268167320)⟩,⟨(126222183934674,126299321942898),(126336746802376,126413982457647)⟩⟩
private theorem minor310Cell10Weight55Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (826827801/10000000000 : ℝ)≤minorWeight p (52331/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52331/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((826827801/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight55Corner3.range
    (RatInterval.point (52331/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight55 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31531/50000:ℚ), (52331/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (826827801/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight55Corner0Sound p hp) (minor310Cell10Weight55Corner1Sound p hp) (minor310Cell10Weight55Corner2Sound p hp) (minor310Cell10Weight55Corner3Sound p hp)


private def minor310Cell10Weight56Corner0 : MinorBoxPowers := ⟨⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(6350473297673,6360563364188),(6350473297673,6360563364188)⟩,⟨(38388882965376,38401328131701),(38419673285286,38432135858017)⟩⟩
private theorem minor310Cell10Weight56Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1153707891/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (52331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52331/50000:ℚ))
  have h0 : (((1153707891/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight56Corner1 : MinorBoxPowers := ⟨⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(9630216782427,9631485608560),(9630216782427,9631485608560)⟩,⟨(77176532247832,77214543533408),(77243890681058,77281951387986)⟩⟩
private theorem minor310Cell10Weight56Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1153707891/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (52331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52331/50000:ℚ))
  have h0 : (((1153707891/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight56Corner2 : MinorBoxPowers := ⟨⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(5358345980035,5362601143856),(5358345980035,5362601143856)⟩,⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(9630216782427,9631485608560),(9630216782427,9631485608560)⟩,⟨(77176532247832,77214543533408),(77243890681058,77281951387986)⟩⟩
private theorem minor310Cell10Weight56Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1153707891/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (52331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52331/50000:ℚ))
  have h0 : (((1153707891/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight56Corner3 : MinorBoxPowers := ⟨⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(16815489065019,16826625576044),(16815489065019,16826625576044)⟩,⟨(11538186448312,11540289632496),(11538186448312,11540289632496)⟩,⟨(14584480920382,14603805248743),(14584480920382,14603805248743)⟩,⟨(126222183934674,126299321942898),(126336746802376,126413982457647)⟩⟩
private theorem minor310Cell10Weight56Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (1153707891/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (52331/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52331/50000:ℚ))
  have h0 : (((1153707891/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52331/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight56 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31531/50000:ℚ), (52331/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1153707891/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31531/50000:ℚ), (52331/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight56Corner0Sound p hp) (minor310Cell10Weight56Corner1Sound p hp) (minor310Cell10Weight56Corner2Sound p hp) (minor310Cell10Weight56Corner3Sound p hp)


private theorem minor310Cell10Weight57First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27469/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27469/50000 : ℝ)
  have h2 : (⟨(27469/50000:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27469/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (304951468489/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(9454524215711/2000000000000:ℚ), (47366256041691/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) (right:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9454524215711/2000000000000:ℚ), (6111376673017/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3368174251847/625000000000:ℚ), (13982829827863/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1521108610539/10000000000000:ℚ), (304951468489/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) (right:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6297389647631/10000000000000:ℚ), (6318594427093/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47572193602459/10000000000000:ℚ), (49633929663821/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47572193602459/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight57Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27469/50000 : ℝ)^p+(41/25 : ℝ)^p) (27469/50000 : ℝ) := by
  let v0 : ℝ := (27469/50000 : ℝ)
  have h0 : (⟨(27469/50000:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27469/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1521108610539/10000000000000:ℚ), (304951468489/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) (right:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(9454524215711/2000000000000:ℚ), (47366256041691/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) (right:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24396864844547/5000000000000:ℚ), (6111376673017/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55624851845567/10000000000000:ℚ), (13982829827863/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6297389647631/10000000000000:ℚ), (6318594427093/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(24653128709237/5000000000000:ℚ), (49633929663821/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (24653128709237/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell10Weight57Data : MinorBoxPowers := ⟨⟨(1521108610539,1524757342445),(1521108610539,1524757342445)⟩,⟨(1521108610539,1524757342445),(1521108610539,1524757342445)⟩,⟨(47272621078555,47366256041691),(47272621078555,47366256041691)⟩,⟨(2539972820646,2552172863618),(2539972820646,2552172863618)⟩,⟨(151328968921326,151428069635234),(151839776923703,151939335522334)⟩⟩

private theorem minor310Cell10Weight57 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(21081331/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight57First p hp y hy)
  have boundY : minorWeight p (27469/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27469/50000 : ℝ) (27469/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27469/50000 : ℝ) y,minorWeight_swap p (27469/50000 : ℝ) (27469/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27469/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell10Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27469/50000:ℚ)) (RatInterval.point_contains (27469/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell10Weight57Data.range (RatInterval.point (27469/50000:ℚ)) (RatInterval.point (27469/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((21081331/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell10Weight58First (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27469/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27469/50000 : ℝ)
  have h2 : (⟨(27469/50000:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27469/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(9454524215711/2000000000000:ℚ), (7437129464221/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) (right:=powerIntervalFromScaled (59/25:ℚ) (148232587413708,148742589284420)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9454524215711/2000000000000:ℚ), (74371294642211/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3368174251847/625000000000:ℚ), (170161522141379/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1521108610539/10000000000000:ℚ), (304951468489/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) (right:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6297389647631/10000000000000:ℚ), (6318594427093/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(47572193602459/10000000000000:ℚ), (40966033123437/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (47572193602459/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell10Weight58Second (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27469/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27469/50000 : ℝ)
  have h0 : (⟨(27469/50000:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27469/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(57/50:ℚ), (143/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(207/50:ℚ), (518/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1521108610539/10000000000000:ℚ), (304951468489/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) (right:=powerIntervalFromScaled (27469/50000:ℚ) (1521108610539,1524757342445)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1521108610539/10000000000000:ℚ), (1524757342447/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(867031908007/5000000000000:ℚ), (21804029997/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(9454524215711/2000000000000:ℚ), (47366256041691/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) (right:=powerIntervalFromScaled (41/25:ℚ) (47272621078555,47366256041691)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(195708651265217/10000000000000:ℚ), (6133930157399/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-97275850610377/5000000000000:ℚ), (-193964328865457/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-193964328865457/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell10Weight58Data : MinorBoxPowers := ⟨⟨(1521108610539,1524757342445),(1521108610539,1524757342445)⟩,⟨(47272621078555,47366256041691),(47272621078555,47366256041691)⟩,⟨(0,2),(0,2)⟩,⟨(8875562710733,8879265255190),(8875562710733,8879265255190)⟩,⟨(143715570414987,143807896610561),(144197716938256,144290469322987)⟩⟩

private theorem minor310Cell10Weight58 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(154458999/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell10Weight58First p hp y hy)
  have boundY : minorWeight p (27469/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27469/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27469/50000 : ℝ) y,minorWeight_swap p (27469/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27469/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell10Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell10Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27469/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell10Weight58Data.range (RatInterval.point (27469/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((154458999/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell10Weight59Corner0 : MinorBoxPowers := ⟨⟨(1938021768705,1942071966421),(1938021768705,1942071966421)⟩,⟨(1938021768705,1942071966421),(1938021768705,1942071966421)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(3029602740040,3042278874133),(3029602740040,3042278874133)⟩,⟨(201867933392487,202014156739634),(202610764851272,202757705720502)⟩⟩
private theorem minor310Cell10Weight59Corner0Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (149419857/10000000000 : ℝ)≤minorWeight p (29669/50000 : ℝ) (29669/50000 : ℝ) (86469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29669/50000:ℚ))
    (RatInterval.point_contains (29669/50000:ℚ)) (RatInterval.point_contains (86469/50000:ℚ))
  have h0 : (((149419857/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight59Corner0.range
    (RatInterval.point (29669/50000:ℚ)) (RatInterval.point (29669/50000:ℚ))
    (RatInterval.point (86469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight59Corner1 : MinorBoxPowers := ⟨⟨(1938021768705,1942071966421),(1938021768705,1942071966421)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(10298989217278,10300053886527),(10298989217278,10300053886527)⟩,⟨(595408798123681,595995397322708),(597604746997064,598194040285131)⟩⟩
private theorem minor310Cell10Weight59Corner1Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (149419857/10000000000 : ℝ)≤minorWeight p (29669/50000 : ℝ) (86469/50000 : ℝ) (86469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29669/50000:ℚ))
    (RatInterval.point_contains (86469/50000:ℚ)) (RatInterval.point_contains (86469/50000:ℚ))
  have h0 : (((149419857/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight59Corner1.range
    (RatInterval.point (29669/50000:ℚ)) (RatInterval.point (86469/50000:ℚ))
    (RatInterval.point (86469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight59Corner2 : MinorBoxPowers := ⟨⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(1938021768705,1942071966421),(1938021768705,1942071966421)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(10298989217278,10300053886527),(10298989217278,10300053886527)⟩,⟨(595408798123681,595995397322708),(597604746997064,598194040285131)⟩⟩
private theorem minor310Cell10Weight59Corner2Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (149419857/10000000000 : ℝ)≤minorWeight p (86469/50000 : ℝ) (29669/50000 : ℝ) (86469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86469/50000:ℚ))
    (RatInterval.point_contains (29669/50000:ℚ)) (RatInterval.point_contains (86469/50000:ℚ))
  have h0 : (((149419857/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight59Corner2.range
    (RatInterval.point (86469/50000:ℚ)) (RatInterval.point (29669/50000:ℚ))
    (RatInterval.point (86469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell10Weight59Corner3 : MinorBoxPowers := ⟨⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(55843927792314,55966418876834),(55843927792314,55966418876834)⟩,⟨(34865041400225,35018158870518),(34865041400225,35018158870518)⟩,⟨(1143811732286519,1145118751474691),(1148033669412094,1149346533309288)⟩⟩
private theorem minor310Cell10Weight59Corner3Sound (p : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p) :
    (149419857/10000000000 : ℝ)≤minorWeight p (86469/50000 : ℝ) (86469/50000 : ℝ) (86469/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell10Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86469/50000:ℚ))
    (RatInterval.point_contains (86469/50000:ℚ)) (RatInterval.point_contains (86469/50000:ℚ))
  have h0 : (((149419857/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell10Weight59Corner3.range
    (RatInterval.point (86469/50000:ℚ)) (RatInterval.point (86469/50000:ℚ))
    (RatInterval.point (86469/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell10Weight59 (p x y z : ℝ) (hp : (⟨(157/50:ℚ), (393/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29669/50000:ℚ), (86469/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29669/50000:ℚ), (86469/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29669/50000:ℚ), (86469/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (149419857/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(157/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29669/50000:ℚ), (86469/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell10Weight59Corner0Sound p hp) (minor310Cell10Weight59Corner1Sound p hp) (minor310Cell10Weight59Corner2Sound p hp) (minor310Cell10Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((122093/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((129493/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (795421711/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((122093/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((129493/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1915075651/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((18257/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((30157/150000 : ℚ) : ℝ))) (hy : (((18257/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((30157/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(717159/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((18257/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((30157/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((18257/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((30157/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(18257/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(48413069/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((166007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((182407/150000 : ℚ) : ℝ))) (hy : (((166007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((182407/150000 : ℚ) : ℝ))) (hz : (((166007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((182407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (174990021/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((119593/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((131993/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1515198093/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((119593/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((131993/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1822459877/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((13507/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34907/150000 : ℚ) : ℝ))) (hy : (((13507/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((34907/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(5418377/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((13507/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34907/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((13507/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((34907/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(13507/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(60907309/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((159007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((189407/150000 : ℚ) : ℝ))) (hy : (((159007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((189407/150000 : ℚ) : ℝ))) (hz : (((159007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((189407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (390623963/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((39031/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44831/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (719755817/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((39031/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44831/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1735645653/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((2919/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13219/50000 : ℚ) : ℝ))) (hy : (((2919/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13219/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7850181/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((2919/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13219/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((2919/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13219/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2919/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(75051729/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((50669/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65469/50000 : ℚ) : ℝ))) (hy : (((50669/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65469/50000 : ℚ) : ℝ))) (hz : (((50669/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65469/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (700454581/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((114593/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((136993/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (682171907/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((114593/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((136993/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (827095499/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((4007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44407/150000 : ℚ) : ℝ))) (hy : (((4007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((44407/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(22018077/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((4007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44407/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((4007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(4007/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(91016163/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((145007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203407/150000 : ℚ) : ℝ))) (hy : (((145007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203407/150000 : ℚ) : ℝ))) (hz : (((145007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (315211109/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((112093/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((139493/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1290185613/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((112093/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((139493/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (394423323/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49157/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((49157/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(15042291/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49157/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((49157/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(108987721/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((138007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((210407/150000 : ℚ) : ℝ))) (hy : (((138007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((210407/150000 : ℚ) : ℝ))) (hz : (((138007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((210407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (70569771/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((36531/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47331/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1217459121/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36531/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47331/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (188223161/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17969/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17969/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(10059031/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17969/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17969/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(12916877/500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((43669/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72469/50000 : ℚ) : ℝ))) (hy : (((43669/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72469/50000 : ℚ) : ℝ))) (hz : (((43669/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72469/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (486726949/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((107093/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((144493/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (229303861/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((107093/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((144493/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (57525263/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58657/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58657/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(52851577/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58657/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58657/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(75886431/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((124007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((224407/150000 : ℚ) : ℝ))) (hy : (((124007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((224407/150000 : ℚ) : ℝ))) (hz : (((124007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((224407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (416159261/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((104593/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((146993/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (8419197/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((104593/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((146993/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (343606359/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63407/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((63407/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(68351201/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((63407/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((63407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(354044963/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((117007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((231407/150000 : ℚ) : ℝ))) (hy : (((117007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((231407/150000 : ℚ) : ℝ))) (hz : (((117007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((231407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (353237367/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((34031/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49831/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1011104273/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((34031/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((49831/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (328596513/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22719/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22719/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(87192081/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22719/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22719/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(51286121/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((36669/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79469/50000 : ℚ) : ℝ))) (hy : (((36669/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79469/50000 : ℚ) : ℝ))) (hz : (((36669/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79469/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2978637/100000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((99593/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((151993/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (236759317/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((99593/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((151993/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (157215991/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72907/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72907/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(109858987/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72907/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72907/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(94545319/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((103007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((245407/150000 : ℚ) : ℝ))) (hy : (((103007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((245407/150000 : ℚ) : ℝ))) (hz : (((103007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((245407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (31203843/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((97093/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((154493/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (221395947/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((97093/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((154493/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (602119239/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((77657/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((77657/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27369861/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((77657/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((77657/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(541783209/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((96007/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((252407/150000 : ℚ) : ℝ))) (hy : (((96007/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((252407/150000 : ℚ) : ℝ))) (hz : (((96007/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((252407/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (197041609/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((31531/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52331/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (826827801/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31531/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52331/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1153707891/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27469/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27469/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(21081331/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27469/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27469/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(154458999/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((157/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((393/125 : ℚ) : ℝ)))
    (hx : (((29669/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86469/50000 : ℚ) : ℝ))) (hy : (((29669/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86469/50000 : ℚ) : ℝ))) (hz : (((29669/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86469/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (149419857/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell10Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell10Weight59⟩

#print axioms solution
