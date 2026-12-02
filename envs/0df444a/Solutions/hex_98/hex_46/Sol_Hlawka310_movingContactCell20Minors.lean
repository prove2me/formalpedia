-- Prove2me | solution 1 for Hlawka310.movingContactCell20Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:29:42.458703+00:00
-- url     : https://prove2.me/submissions/963932fc-0fc6-4429-ab88-8356d99efb07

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

private def minor310Cell20Weight0Corner0 : MinorBoxPowers := ⟨⟨(5024269301556,5028615690503),(5024269301556,5028615690503)⟩,⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(7604482755171,7611521369320),(7604482755171,7611521369320)⟩,⟨(46977642555438,46994680090297),(46995185276575,47012233287647)⟩⟩
private theorem minor310Cell20Weight0Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (62943899/400000000 : ℝ)≤minorWeight p (120839/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120839/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((62943899/400000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight0Corner0.range
    (RatInterval.point (120839/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight0Corner1 : MinorBoxPowers := ⟨⟨(5024269301556,5028615690503),(5024269301556,5028615690503)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(7879469458280,7885816170972),(7879469458280,7885816170972)⟩,⟨(50035914208985,50054800812867),(50054069354589,50072967068927)⟩⟩
private theorem minor310Cell20Weight0Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (62943899/400000000 : ℝ)≤minorWeight p (120839/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120839/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((62943899/400000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight0Corner1.range
    (RatInterval.point (120839/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight0Corner2 : MinorBoxPowers := ⟨⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(8158912424001,8164522893674),(8158912424001,8164522893674)⟩,⟨(50335030719059,50354100570656),(50351319872429,50370399715239)⟩⟩
private theorem minor310Cell20Weight0Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (62943899/400000000 : ℝ)≤minorWeight p (128239/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (128239/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((62943899/400000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight0Corner2.range
    (RatInterval.point (128239/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight0Corner3 : MinorBoxPowers := ⟨⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(8453947931433,8458746095454),(8453947931433,8458746095454)⟩,⟨(53478765593549,53499786145259),(53495622017697,53516653148051)⟩⟩
private theorem minor310Cell20Weight0Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (62943899/400000000 : ℝ)≤minorWeight p (128239/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (128239/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((62943899/400000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight0Corner3.range
    (RatInterval.point (128239/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight0 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120839/150000:ℚ), (128239/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (62943899/400000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight0Corner0Sound p hp) (minor310Cell20Weight0Corner1Sound p hp) (minor310Cell20Weight0Corner2Sound p hp) (minor310Cell20Weight0Corner3Sound p hp)


private def minor310Cell20Weight1Corner0 : MinorBoxPowers := ⟨⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(9648437630420,9649604284886),(9648437630420,9649604284886)⟩,⟨(47269197381991,47286409227385),(47284922439818,47302143698689)⟩⟩
private theorem minor310Cell20Weight1Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1935400791/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (128239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128239/150000:ℚ))
  have h0 : (((1935400791/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight1Corner1 : MinorBoxPowers := ⟨⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(9997336055147,9997345053769),(9997336055147,9997345053769)⟩,⟨(50335030719059,50354100570656),(50351319872429,50370399715239)⟩⟩
private theorem minor310Cell20Weight1Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1935400791/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (128239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128239/150000:ℚ))
  have h0 : (((1935400791/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight1Corner2 : MinorBoxPowers := ⟨⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(9530176807352,9530752967333),(9530176807352,9530752967333)⟩,⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(9997336055147,9997345053769),(9997336055147,9997345053769)⟩,⟨(50335030719059,50354100570656),(50351319872429,50370399715239)⟩⟩
private theorem minor310Cell20Weight1Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1935400791/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (128239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (128239/150000:ℚ))
  have h0 : (((1935400791/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (128239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight1Corner3 : MinorBoxPowers := ⟨⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(10484844994787,10485469432560),(10484844994787,10485469432560)⟩,⟨(6071017741497,6074825210111),(6071017741497,6074825210111)⟩,⟨(10357617283916,10358851041794),(10357617283916,10358851041794)⟩,⟨(53478765593549,53499786145259),(53495622017697,53516653148051)⟩⟩
private theorem minor310Cell20Weight1Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1935400791/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (128239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (128239/150000:ℚ))
  have h0 : (((1935400791/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (128239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight1 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120839/150000:ℚ), (128239/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1935400791/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120839/150000:ℚ), (128239/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight1Corner0Sound p hp) (minor310Cell20Weight1Corner1Sound p hp) (minor310Cell20Weight1Corner2Sound p hp) (minor310Cell20Weight1Corner3Sound p hp)


private theorem minor310Cell20Weight2First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (31411/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (31411/150000 : ℝ)
  have h2 : (⟨(31411/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31411/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15120823749/10000000000000:ℚ), (34651321843/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/150000:ℚ) (15120823749,15244693538)) (right:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(43188945805697/5000000000000:ℚ), (2165311950349/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) (right:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86393012435143/10000000000000:ℚ), (43340890328823/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(25485938668367/2500000000000:ℚ), (102631228298653/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2754823349/400000000000:ℚ), (34651321843/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) (right:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(28787903997/1000000000000:ℚ), (289962261183/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20330758482457/2000000000000:ℚ), (102343349258683/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20330758482457/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight2Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((31411/150000 : ℝ)^p+(197/100 : ℝ)^p) (31411/150000 : ℝ) := by
  let v0 : ℝ := (31411/150000 : ℝ)
  have h0 : (⟨(31411/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31411/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(2754823349/400000000000:ℚ), (34651321843/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) (right:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(43188945805697/5000000000000:ℚ), (2165311950349/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) (right:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86446762195119/10000000000000:ℚ), (43340890328823/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(637544871189/62500000000:ℚ), (102631228298653/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(28787903997/1000000000000:ℚ), (289962261183/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(101717217129057/10000000000000:ℚ), (102343349258683/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (101717217129057/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight2Data : MinorBoxPowers := ⟨⟨(68870583725,69302643686),(68870583725,69302643686)⟩,⟨(68870583725,69302643686),(68870583725,69302643686)⟩,⟨(86377891611394,86612478013960),(86377891611394,86612478013960)⟩,⟨(246663854019,249768455827),(246663854019,249768455827)⟩,⟨(379756612087154,380080466180950),(381500236353144,381825987357394)⟩⟩

private theorem minor310Cell20Weight2 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(6577067/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight2First p hp y hy)
  have boundY : minorWeight p (31411/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (31411/150000 : ℝ) (31411/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (31411/150000 : ℝ) y,minorWeight_swap p (31411/150000 : ℝ) (31411/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(31411/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (31411/150000:ℚ)) (RatInterval.point_contains (31411/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell20Weight2Data.range (RatInterval.point (31411/150000:ℚ)) (RatInterval.point (31411/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((6577067/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight3First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(19511/150000 : ℝ)^p) (31411/150000 : ℝ) := by
  let v0 : ℝ := (19511/150000 : ℝ)
  have h0 : (⟨(19511/150000:ℚ), (19511/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/150000:ℚ)
  let v2 : ℝ := (31411/150000 : ℝ)
  have h2 : (⟨(31411/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31411/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(43188945805697/5000000000000:ℚ), (47647200521653/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) (right:=powerIntervalFromScaled (203/100:ℚ) (95024895475358,95294401043306)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15120823749/10000000000000:ℚ), (7622346769/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/150000:ℚ) (15120823749,15244693538)) (right:=powerIntervalFromScaled (19511/150000:ℚ) (15120823749,15244693538)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(86393012435143/10000000000000:ℚ), (23827411434211/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(25485938668367/2500000000000:ℚ), (14105827569053/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2754823349/400000000000:ℚ), (34651321843/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) (right:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(28787903997/1000000000000:ℚ), (289962261183/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(20330758482457/2000000000000:ℚ), (56279370756227/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (20330758482457/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight3Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((31411/150000 : ℝ)^p+(19511/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (31411/150000 : ℝ)
  have h0 : (⟨(31411/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (31411/150000:ℚ)
  let v2 : ℝ := (19511/150000 : ℝ)
  have h2 : (⟨(19511/150000:ℚ), (19511/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (19511/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2754823349/400000000000:ℚ), (34651321843/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) (right:=powerIntervalFromScaled (31411/150000:ℚ) (68870583725,69302643686)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(15120823749/10000000000000:ℚ), (7622346769/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (19511/150000:ℚ) (15120823749,15244693538)) (right:=powerIntervalFromScaled (19511/150000:ℚ) (15120823749,15244693538)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(41995703737/5000000000000:ℚ), (10568417153/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(99109860819/10000000000000:ℚ), (50052023637/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(43188945805697/5000000000000:ℚ), (2165311950349/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) (right:=powerIntervalFromScaled (197/100:ℚ) (86377891611394,86612478013960)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(180529793467813/5000000000000:ℚ), (362386608010409/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-36228749814959/1000000000000:ℚ), (-11279983840261/312500000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-11279983840261/312500000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight3Data : MinorBoxPowers := ⟨⟨(68870583725,69302643686),(68870583725,69302643686)⟩,⟨(86377891611394,86612478013960),(86377891611394,86612478013960)⟩,⟨(15120823749,15244693538),(15120823749,15244693538)⟩,⟨(3505102868207,3517539162109),(3505102868207,3517539162109)⟩,⟨(379359024831532,379682446647910),(381099623969335,381424938976643)⟩⟩

private theorem minor310Cell20Weight3 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(19511/150000 : ℝ)^p) : minorWeight p x y z≤(11590403/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(19511/150000:ℚ), (31411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(19511/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight3First p hp y hy)
  have boundY : minorWeight p (31411/150000 : ℝ) y (19511/150000 : ℝ)≤minorWeight p (31411/150000 : ℝ) (197/100 : ℝ) (19511/150000 : ℝ) := by
    rw [minorWeight_swap p (31411/150000 : ℝ) y,minorWeight_swap p (31411/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(31411/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (31411/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (19511/150000:ℚ))
  have exactUpper : ((minor310Cell20Weight3Data.range (RatInterval.point (31411/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (19511/150000:ℚ))).hi:ℝ)≤
      (((11590403/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight4Corner0 : MinorBoxPowers := ⟨⟨(14139202261386,14145363780919),(14139202261386,14145363780919)⟩,⟨(14139202261386,14145363780919),(14139202261386,14145363780919)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(12931118589582,12942391177465),(12931118589582,12942391177465)⟩,⟨(137323121233200,137407466217780),(137458879459023,137543339681826)⟩⟩
private theorem minor310Cell20Weight4Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (853348969/10000000000 : ℝ)≤minorWeight p (167261/150000 : ℝ) (167261/150000 : ℝ) (183661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167261/150000:ℚ))
    (RatInterval.point_contains (167261/150000:ℚ)) (RatInterval.point_contains (183661/150000:ℚ))
  have h0 : (((853348969/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight4Corner0.range
    (RatInterval.point (167261/150000:ℚ)) (RatInterval.point (167261/150000:ℚ))
    (RatInterval.point (183661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight4Corner1 : MinorBoxPowers := ⟨⟨(14139202261386,14145363780919),(14139202261386,14145363780919)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(14440105169610,14458101614884),(14440105169610,14458101614884)⟩,⟨(162124977581246,162230869070004),(162318709303268,162424772791182)⟩⟩
private theorem minor310Cell20Weight4Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (853348969/10000000000 : ℝ)≤minorWeight p (167261/150000 : ℝ) (183661/150000 : ℝ) (183661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167261/150000:ℚ))
    (RatInterval.point_contains (183661/150000:ℚ)) (RatInterval.point_contains (183661/150000:ℚ))
  have h0 : (((853348969/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight4Corner1.range
    (RatInterval.point (167261/150000:ℚ)) (RatInterval.point (183661/150000:ℚ))
    (RatInterval.point (183661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight4Corner2 : MinorBoxPowers := ⟨⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(14139202261386,14145363780919),(14139202261386,14145363780919)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(14440105169610,14458101614884),(14440105169610,14458101614884)⟩,⟨(162124977581246,162230869070004),(162318709303268,162424772791182)⟩⟩
private theorem minor310Cell20Weight4Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (853348969/10000000000 : ℝ)≤minorWeight p (183661/150000 : ℝ) (167261/150000 : ℝ) (183661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (183661/150000:ℚ))
    (RatInterval.point_contains (167261/150000:ℚ)) (RatInterval.point_contains (183661/150000:ℚ))
  have h0 : (((853348969/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight4Corner2.range
    (RatInterval.point (183661/150000:ℚ)) (RatInterval.point (167261/150000:ℚ))
    (RatInterval.point (183661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight4Corner3 : MinorBoxPowers := ⟨⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(19037226635876,19052649711456),(19037226635876,19052649711456)⟩,⟨(16125181736203,16151320064432),(16125181736203,16151320064432)⟩,⟨(188575841226817,188705693358271),(188833420909698,188963510863463)⟩⟩
private theorem minor310Cell20Weight4Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (853348969/10000000000 : ℝ)≤minorWeight p (183661/150000 : ℝ) (183661/150000 : ℝ) (183661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (183661/150000:ℚ))
    (RatInterval.point_contains (183661/150000:ℚ)) (RatInterval.point_contains (183661/150000:ℚ))
  have h0 : (((853348969/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight4Corner3.range
    (RatInterval.point (183661/150000:ℚ)) (RatInterval.point (183661/150000:ℚ))
    (RatInterval.point (183661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight4 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167261/150000:ℚ), (183661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167261/150000:ℚ), (183661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167261/150000:ℚ), (183661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (853348969/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167261/150000:ℚ), (183661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight4Corner0Sound p hp) (minor310Cell20Weight4Corner1Sound p hp) (minor310Cell20Weight4Corner2Sound p hp) (minor310Cell20Weight4Corner3Sound p hp)


private def minor310Cell20Weight5Corner0 : MinorBoxPowers := ⟨⟨(4700722878147,4705182817937),(4700722878147,4705182817937)⟩,⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(7284992523151,7292792836296),(7284992523151,7292792836296)⟩,⟨(46104119954902,46120637791773),(46125665412297,46142196021146)⟩⟩
private theorem minor310Cell20Weight5Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (373887777/2500000000 : ℝ)≤minorWeight p (118339/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118339/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((373887777/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight5Corner0.range
    (RatInterval.point (118339/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight5Corner1 : MinorBoxPowers := ⟨⟨(4700722878147,4705182817937),(4700722878147,4705182817937)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(7821510831284,7828006103602),(7821510831284,7828006103602)⟩,⟨(52254939780451,52275195646271),(52278248796240,52298519163984)⟩⟩
private theorem minor310Cell20Weight5Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (373887777/2500000000 : ℝ)≤minorWeight p (118339/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118339/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((373887777/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight5Corner1.range
    (RatInterval.point (118339/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight5Corner2 : MinorBoxPowers := ⟨⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(8197272843367,8202779703063),(8197272843367,8202779703063)⟩,⟨(51745341268334,51765280693947),(51764928801204,51784880368211)⟩⟩
private theorem minor310Cell20Weight5Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (373887777/2500000000 : ℝ)≤minorWeight p (130739/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130739/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((373887777/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight5Corner2.range
    (RatInterval.point (130739/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight5Corner3 : MinorBoxPowers := ⟨⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(8800977918320,8804776307712),(8800977918320,8804776307712)⟩,⟨(58180989916048,58205008406895),(58202200193687,58226232414881)⟩⟩
private theorem minor310Cell20Weight5Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (373887777/2500000000 : ℝ)≤minorWeight p (130739/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130739/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((373887777/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight5Corner3.range
    (RatInterval.point (130739/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight5 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118339/150000:ℚ), (130739/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (373887777/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight5Corner0Sound p hp) (minor310Cell20Weight5Corner1Sound p hp) (minor310Cell20Weight5Corner2Sound p hp) (minor310Cell20Weight5Corner3Sound p hp)


private def minor310Cell20Weight6Corner0 : MinorBoxPowers := ⟨⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(9304123506337,9306390952414),(9304123506337,9306390952414)⟩,⟨(45619901841033,45636133262203),(45637907451083,45654149501098)⟩⟩
private theorem minor310Cell20Weight6Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (115095191/625000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (130739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130739/150000:ℚ))
  have h0 : (((115095191/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight6Corner1 : MinorBoxPowers := ⟨⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(9989344882531,9989380860433),(9989344882531,9989380860433)⟩,⟨(51745341268334,51765280693947),(51764928801204,51784880368211)⟩⟩
private theorem minor310Cell20Weight6Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (115095191/625000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (130739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130739/150000:ℚ))
  have h0 : (((115095191/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight6Corner2 : MinorBoxPowers := ⟨⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(9075722364369,9076828188978),(9075722364369,9076828188978)⟩,⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(9989344882531,9989380860433),(9989344882531,9989380860433)⟩,⟨(51745341268334,51765280693947),(51764928801204,51784880368211)⟩⟩
private theorem minor310Cell20Weight6Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (115095191/625000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (130739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (130739/150000:ℚ))
  have h0 : (((115095191/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (130739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight6Corner3 : MinorBoxPowers := ⟨⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(10985564404965,10986863362260),(10985564404965,10986863362260)⟩,⟨(6455939573099,6459489567916),(6455939573099,6459489567916)⟩,⟨(10722494948364,10725030801044),(10722494948364,10725030801044)⟩,⟨(58180989916048,58205008406895),(58202200193687,58226232414881)⟩⟩
private theorem minor310Cell20Weight6Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (115095191/625000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (130739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (130739/150000:ℚ))
  have h0 : (((115095191/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (130739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight6 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118339/150000:ℚ), (130739/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (115095191/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118339/150000:ℚ), (130739/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight6Corner0Sound p hp) (minor310Cell20Weight6Corner1Sound p hp) (minor310Cell20Weight6Corner2Sound p hp) (minor310Cell20Weight6Corner3Sound p hp)


private theorem minor310Cell20Weight7First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (36161/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (36161/150000 : ℝ)
  have h2 : (⟨(36161/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36161/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6219995569/10000000000000:ℚ), (27112800509/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/150000:ℚ) (6219995569,6277951806)) (right:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1028299238489/125000000000:ℚ), (41241144820017/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) (right:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82270159074689/10000000000000:ℚ), (8259074084207/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(97078787708133/10000000000000:ℚ), (97787437157011/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10783580051/1000000000000:ℚ), (27112800509/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) (right:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(450753646131/10000000000000:ℚ), (453759829319/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48312513939407/5000000000000:ℚ), (608354271943/62500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48312513939407/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight7Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((36161/150000 : ℝ)^p+(97/50 : ℝ)^p) (36161/150000 : ℝ) := by
  let v0 : ℝ := (36161/150000 : ℝ)
  have h0 : (⟨(36161/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36161/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(10783580051/1000000000000:ℚ), (27112800509/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) (right:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1028299238489/125000000000:ℚ), (41241144820017/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) (right:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8237177487963/1000000000000:ℚ), (8259074084207/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(97198694357963/10000000000000:ℚ), (97787437157011/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(450753646131/10000000000000:ℚ), (453759829319/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(24186233632161/2500000000000:ℚ), (608354271943/62500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (24186233632161/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight7Data : MinorBoxPowers := ⟨⟨(107835800510,108451202036),(107835800510,108451202036)⟩,⟨(107835800510,108451202036),(107835800510,108451202036)⟩,⟨(82263939079120,82482289640034),(82263939079120,82482289640034)⟩,⟨(344293831283,348234702993),(344293831283,348234702993)⟩,⟨(350375633293807,350667813094020),(351949313412787,352243175487886)⟩⟩

private theorem minor310Cell20Weight7 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(9938897/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight7First p hp y hy)
  have boundY : minorWeight p (36161/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (36161/150000 : ℝ) (36161/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (36161/150000 : ℝ) y,minorWeight_swap p (36161/150000 : ℝ) (36161/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(36161/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (36161/150000:ℚ)) (RatInterval.point_contains (36161/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell20Weight7Data.range (RatInterval.point (36161/150000:ℚ)) (RatInterval.point (36161/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((9938897/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight8First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(14761/150000 : ℝ)^p) (36161/150000 : ℝ) := by
  let v0 : ℝ := (14761/150000 : ℝ)
  have h0 : (⟨(14761/150000:ℚ), (14761/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/150000:ℚ)
  let v2 : ℝ := (36161/150000 : ℝ)
  have h2 : (⟨(36161/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36161/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1028299238489/125000000000:ℚ), (99851186461911/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) (right:=powerIntervalFromScaled (103/50:ℚ) (99562951082120,99851186461911)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6219995569/10000000000000:ℚ), (3138975903/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/150000:ℚ) (6219995569,6277951806)) (right:=powerIntervalFromScaled (14761/150000:ℚ) (6219995569,6277951806)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82270159074689/10000000000000:ℚ), (99857464413717/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(97078787708133/10000000000000:ℚ), (118231237865841/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(10783580051/1000000000000:ℚ), (27112800509/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) (right:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(450753646131/10000000000000:ℚ), (453759829319/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(48312513939407/5000000000000:ℚ), (11778048421971/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (48312513939407/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight8Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((36161/150000 : ℝ)^p+(14761/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (36161/150000 : ℝ)
  have h0 : (⟨(36161/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (36161/150000:ℚ)
  let v2 : ℝ := (14761/150000 : ℝ)
  have h2 : (⟨(14761/150000:ℚ), (14761/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14761/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(10783580051/1000000000000:ℚ), (27112800509/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) (right:=powerIntervalFromScaled (36161/150000:ℚ) (107835800510,108451202036)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(6219995569/10000000000000:ℚ), (3138975903/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14761/150000:ℚ) (6219995569,6277951806)) (right:=powerIntervalFromScaled (14761/150000:ℚ) (6219995569,6277951806)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(114055796079/10000000000000:ℚ), (57364576921/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(134585839373/10000000000000:ℚ), (135839318149/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1028299238489/125000000000:ℚ), (41241144820017/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) (right:=powerIntervalFromScaled (97/50:ℚ) (82263939079120,82482289640034)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(343863265350721/10000000000000:ℚ), (345105899853903/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-34497131401453/1000000000000:ℚ), (-85931856508143/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-85931856508143/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight8Data : MinorBoxPowers := ⟨⟨(107835800510,108451202036),(107835800510,108451202036)⟩,⟨(82263939079120,82482289640034),(82263939079120,82482289640034)⟩,⟨(6219995569,6277951806),(6219995569,6277951806)⟩,⟨(4066510228279,4078890676371),(4066510228279,4078890676371)⟩,⟨(349648351421439,349939754312190),(351216708620053,351509787329743)⟩⟩

private theorem minor310Cell20Weight8 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(14761/150000 : ℝ)^p) : minorWeight p x y z≤(116656941/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(14761/150000:ℚ), (36161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(14761/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight8First p hp y hy)
  have boundY : minorWeight p (36161/150000 : ℝ) y (14761/150000 : ℝ)≤minorWeight p (36161/150000 : ℝ) (97/50 : ℝ) (14761/150000 : ℝ) := by
    rw [minorWeight_swap p (36161/150000 : ℝ) y,minorWeight_swap p (36161/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(36161/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (36161/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (14761/150000:ℚ))
  have exactUpper : ((minor310Cell20Weight8Data.range (RatInterval.point (36161/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (14761/150000:ℚ))).hi:ℝ)≤
      (((116656941/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight9Corner0 : MinorBoxPowers := ⟨⟨(12341909397159,12345176409158),(12341909397159,12345176409158)⟩,⟨(12341909397159,12345176409158),(12341909397159,12345176409158)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(11690103350026,11696293115566),(11690103350026,11696293115566)⟩,⟨(131552336309157,131631812288805),(131682716051886,131762301391231)⟩⟩
private theorem minor310Cell20Weight9Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (381269397/5000000000 : ℝ)≤minorWeight p (160261/150000 : ℝ) (160261/150000 : ℝ) (190661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (160261/150000:ℚ))
    (RatInterval.point_contains (160261/150000:ℚ)) (RatInterval.point_contains (190661/150000:ℚ))
  have h0 : (((381269397/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight9Corner0.range
    (RatInterval.point (160261/150000:ℚ)) (RatInterval.point (160261/150000:ℚ))
    (RatInterval.point (190661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight9Corner1 : MinorBoxPowers := ⟨⟨(12341909397159,12345176409158),(12341909397159,12345176409158)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(14349292622343,14366868641280),(14349292622343,14366868641280)⟩,⟨(178198431436038,178318772057217),(178440150354557,178560710943880)⟩⟩
private theorem minor310Cell20Weight9Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (381269397/5000000000 : ℝ)≤minorWeight p (160261/150000 : ℝ) (190661/150000 : ℝ) (190661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (160261/150000:ℚ))
    (RatInterval.point_contains (190661/150000:ℚ)) (RatInterval.point_contains (190661/150000:ℚ))
  have h0 : (((381269397/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight9Corner1.range
    (RatInterval.point (160261/150000:ℚ)) (RatInterval.point (190661/150000:ℚ))
    (RatInterval.point (190661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight9Corner2 : MinorBoxPowers := ⟨⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(12341909397159,12345176409158),(12341909397159,12345176409158)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(14349292622343,14366868641280),(14349292622343,14366868641280)⟩,⟨(178198431436038,178318772057217),(178440150354557,178560710943880)⟩⟩
private theorem minor310Cell20Weight9Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (381269397/5000000000 : ℝ)≤minorWeight p (190661/150000 : ℝ) (160261/150000 : ℝ) (190661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (190661/150000:ℚ))
    (RatInterval.point_contains (160261/150000:ℚ)) (RatInterval.point_contains (190661/150000:ℚ))
  have h0 : (((381269397/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight9Corner2.range
    (RatInterval.point (190661/150000:ℚ)) (RatInterval.point (160261/150000:ℚ))
    (RatInterval.point (190661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight9Corner3 : MinorBoxPowers := ⟨⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(21441863737874,21462445936571),(21441863737874,21462445936571)⟩,⟨(17613377110234,17647207753463),(17613377110234,17647207753463)⟩,⟨(230440513905698,230610030266031),(230813479349590,230983357621330)⟩⟩
private theorem minor310Cell20Weight9Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (381269397/5000000000 : ℝ)≤minorWeight p (190661/150000 : ℝ) (190661/150000 : ℝ) (190661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (190661/150000:ℚ))
    (RatInterval.point_contains (190661/150000:ℚ)) (RatInterval.point_contains (190661/150000:ℚ))
  have h0 : (((381269397/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight9Corner3.range
    (RatInterval.point (190661/150000:ℚ)) (RatInterval.point (190661/150000:ℚ))
    (RatInterval.point (190661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight9 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(160261/150000:ℚ), (190661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(160261/150000:ℚ), (190661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(160261/150000:ℚ), (190661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (381269397/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(160261/150000:ℚ), (190661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight9Corner0Sound p hp) (minor310Cell20Weight9Corner1Sound p hp) (minor310Cell20Weight9Corner2Sound p hp) (minor310Cell20Weight9Corner3Sound p hp)


private def minor310Cell20Weight10Corner0 : MinorBoxPowers := ⟨⟨(4391765204945,4396307478062),(4391765204945,4396307478062)⟩,⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(6973262662708,6981760655070),(6973262662708,6981760655070)⟩,⟨(45380097661141,45396187683282),(45405539631128,45421644640902)⟩⟩
private theorem minor310Cell20Weight10Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (28354327/200000000 : ℝ)≤minorWeight p (38613/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (38613/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((28354327/200000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight10Corner0.range
    (RatInterval.point (38613/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight10Corner1 : MinorBoxPowers := ⟨⟨(4391765204945,4396307478062),(4391765204945,4396307478062)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(7757927560538,7764584144416),(7757927560538,7764584144416)⟩,⟨(54670599849190,54692371412213),(54699505837836,54721295691639)⟩⟩
private theorem minor310Cell20Weight10Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (28354327/200000000 : ℝ)≤minorWeight p (38613/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (38613/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((28354327/200000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight10Corner1.range
    (RatInterval.point (38613/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight10Corner2 : MinorBoxPowers := ⟨⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(8229917407697,8235335619248),(8229917407697,8235335619248)⟩,⟨(53330057799372,53350985080047),(53352925073002,53373866689942)⟩⟩
private theorem minor310Cell20Weight10Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (28354327/200000000 : ℝ)≤minorWeight p (44413/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (44413/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((28354327/200000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight10Corner2.range
    (RatInterval.point (44413/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight10Corner3 : MinorBoxPowers := ⟨⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(9155987113403,9158715048004),(9155987113403,9158715048004)⟩,⟨(63216864439002,63244192358516),(63242920338422,63270265632504)⟩⟩
private theorem minor310Cell20Weight10Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (28354327/200000000 : ℝ)≤minorWeight p (44413/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (44413/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((28354327/200000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight10Corner3.range
    (RatInterval.point (44413/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight10 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(38613/50000:ℚ), (44413/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (28354327/200000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight10Corner0Sound p hp) (minor310Cell20Weight10Corner1Sound p hp) (minor310Cell20Weight10Corner2Sound p hp) (minor310Cell20Weight10Corner3Sound p hp)


private def minor310Cell20Weight11Corner0 : MinorBoxPowers := ⟨⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(8967016810026,8970320432603),(8967016810026,8970320432603)⟩,⟨(44138087049024,44153449518478),(44157920807462,44173294831467)⟩⟩
private theorem minor310Cell20Weight11Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1753536409/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (44413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44413/50000:ℚ))
  have h0 : (((1753536409/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight11Corner1 : MinorBoxPowers := ⟨⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(9976028469190,9976109357278),(9976028469190,9976109357278)⟩,⟨(53330057799372,53350985080047),(53352925073002,53373866689942)⟩⟩
private theorem minor310Cell20Weight11Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1753536409/10000000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (44413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44413/50000:ℚ))
  have h0 : (((1753536409/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight11Corner2 : MinorBoxPowers := ⟨⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(8636359957301,8637950711896),(8636359957301,8637950711896)⟩,⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(9976028469190,9976109357278),(9976028469190,9976109357278)⟩,⟨(53330057799372,53350985080047),(53352925073002,53373866689942)⟩⟩
private theorem minor310Cell20Weight11Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1753536409/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (44413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (44413/50000:ℚ))
  have h0 : (((1753536409/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (44413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight11Corner3 : MinorBoxPowers := ⟨⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(11502435420221,11504460804048),(11502435420221,11504460804048)⟩,⟨(6857277041425,6860527908350),(6857277041425,6860527908350)⟩,⟨(11094671439676,11098578950676),(11094671439676,11098578950676)⟩,⟨(63216864439002,63244192358516),(63242920338422,63270265632504)⟩⟩
private theorem minor310Cell20Weight11Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1753536409/10000000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (44413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (44413/50000:ℚ))
  have h0 : (((1753536409/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (44413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight11 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(38613/50000:ℚ), (44413/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1753536409/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(38613/50000:ℚ), (44413/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight11Corner0Sound p hp) (minor310Cell20Weight11Corner1Sound p hp) (minor310Cell20Weight11Corner2Sound p hp) (minor310Cell20Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell20Weight12First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (13637/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (13637/50000 : ℝ)
  have h2 : (⟨(13637/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13637/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1806532037/10000000000000:ℚ), (802881227/50000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/50000:ℚ) (1806532037,1826199097)) (right:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19571590326969/2500000000000:ℚ), (3139570448873/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) (right:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78288167839913/10000000000000:ℚ), (3145993498689/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(92380038051097/10000000000000:ℚ), (18624281512239/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79871952063/5000000000000:ℚ), (802881227/50000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) (right:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(333864759623/5000000000000:ℚ), (335925505377/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(91708187040343/10000000000000:ℚ), (92453678041949/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (91708187040343/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight12Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13637/50000 : ℝ)^p+(191/100 : ℝ)^p) (13637/50000 : ℝ) := by
  let v0 : ℝ := (13637/50000 : ℝ)
  have h0 : (⟨(13637/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13637/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(79871952063/5000000000000:ℚ), (802881227/50000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) (right:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(19571590326969/2500000000000:ℚ), (3139570448873/400000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) (right:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39223052606001/5000000000000:ℚ), (3145993498689/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(46283202075081/5000000000000:ℚ), (18624281512239/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(333864759623/5000000000000:ℚ), (335925505377/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5743409571213/625000000000:ℚ), (92453678041949/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5743409571213/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight12Data : MinorBoxPowers := ⟨⟨(159743904126,160576245400),(159743904126,160576245400)⟩,⟨(159743904126,160576245400),(159743904126,160576245400)⟩,⟨(78286361307876,78489261221825),(78286361307876,78489261221825)⟩,⟨(461161713340,465979974579),(461161713340,465979974579)⟩,⟨(323087493511234,323350772522017),(324505964796279,324770733160367)⟩⟩

private theorem minor310Cell20Weight12 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(7211359/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight12First p hp y hy)
  have boundY : minorWeight p (13637/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (13637/50000 : ℝ) (13637/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (13637/50000 : ℝ) y,minorWeight_swap p (13637/50000 : ℝ) (13637/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13637/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (13637/50000:ℚ)) (RatInterval.point_contains (13637/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell20Weight12Data.range (RatInterval.point (13637/50000:ℚ)) (RatInterval.point (13637/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((7211359/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight13First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3337/50000 : ℝ)^p) (13637/50000 : ℝ) := by
  let v0 : ℝ := (3337/50000 : ℝ)
  have h0 : (⟨(3337/50000:ℚ), (3337/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/50000:ℚ)
  let v2 : ℝ := (13637/50000 : ℝ)
  have h2 : (⟨(13637/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13637/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19571590326969/2500000000000:ℚ), (26138808297977/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) (right:=powerIntervalFromScaled (209/100:ℚ) (104247389833800,104555233191908)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1806532037/10000000000000:ℚ), (1826199097/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/50000:ℚ) (1806532037,1826199097)) (right:=powerIntervalFromScaled (3337/50000:ℚ) (1806532037,1826199097)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(78288167839913/10000000000000:ℚ), (20911411878201/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(92380038051097/10000000000000:ℚ), (2475911166379/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(79871952063/5000000000000:ℚ), (802881227/50000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) (right:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(333864759623/5000000000000:ℚ), (335925505377/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(91708187040343/10000000000000:ℚ), (15390978599963/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (91708187040343/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight13Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13637/50000 : ℝ)^p+(3337/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (13637/50000 : ℝ)
  have h0 : (⟨(13637/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13637/50000:ℚ)
  let v2 : ℝ := (3337/50000 : ℝ)
  have h2 : (⟨(3337/50000:ℚ), (3337/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3337/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79871952063/5000000000000:ℚ), (802881227/50000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) (right:=powerIntervalFromScaled (13637/50000:ℚ) (159743904126,160576245400)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1806532037/10000000000000:ℚ), (1826199097/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3337/50000:ℚ) (1806532037,1826199097)) (right:=powerIntervalFromScaled (3337/50000:ℚ) (1806532037,1826199097)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(161550436163/10000000000000:ℚ), (162402444497/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(11914344667/625000000000:ℚ), (38456898857/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(19571590326969/2500000000000:ℚ), (3139570448873/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) (right:=powerIntervalFromScaled (191/100:ℚ) (78286361307876,78489261221825)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(327236990266921/10000000000000:ℚ), (82099767238029/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-82052109859361/2500000000000:ℚ), (-81761176443159/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-81761176443159/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight13Data : MinorBoxPowers := ⟨⟨(159743904126,160576245400),(159743904126,160576245400)⟩,⟨(78286361307876,78489261221825),(78286361307876,78489261221825)⟩,⟨(1806532037,1826199097),(1806532037,1826199097)⟩,⟨(4620299502738,4632367436211),(4620299502738,4632367436211)⟩,⟨(321994069525034,322256201469605),(323404956520769,323668568731726)⟩⟩

private theorem minor310Cell20Weight13 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3337/50000 : ℝ)^p) : minorWeight p x y z≤(143864993/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3337/50000:ℚ), (13637/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3337/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight13First p hp y hy)
  have boundY : minorWeight p (13637/50000 : ℝ) y (3337/50000 : ℝ)≤minorWeight p (13637/50000 : ℝ) (191/100 : ℝ) (3337/50000 : ℝ) := by
    rw [minorWeight_swap p (13637/50000 : ℝ) y,minorWeight_swap p (13637/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(13637/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (13637/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (3337/50000:ℚ))
  have exactUpper : ((minor310Cell20Weight13Data.range (RatInterval.point (13637/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (3337/50000:ℚ))).hi:ℝ)≤
      (((143864993/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight14Corner0 : MinorBoxPowers := ⟨⟨(10707854439867,10708775657207),(10707854439867,10708775657207)⟩,⟨(10707854439867,10708775657207),(10707854439867,10708775657207)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(10520668446420,10522478751023),(10520668446420,10522478751023)⟩,⟨(128380382389349,128457207214855),(128515573156281,128592510603835)⟩⟩
private theorem minor310Cell20Weight14Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (342081281/5000000000 : ℝ)≤minorWeight p (51087/50000 : ℝ) (51087/50000 : ℝ) (65887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (51087/50000:ℚ))
    (RatInterval.point_contains (51087/50000:ℚ)) (RatInterval.point_contains (65887/50000:ℚ))
  have h0 : (((342081281/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight14Corner0.range
    (RatInterval.point (51087/50000:ℚ)) (RatInterval.point (51087/50000:ℚ))
    (RatInterval.point (65887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight14Corner1 : MinorBoxPowers := ⟨⟨(10707854439867,10708775657207),(10707854439867,10708775657207)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(14204329806589,14221238765679),(14204329806589,14221238765679)⟩,⟨(198076029988168,198214707305555),(198382899901221,198521864095407)⟩⟩
private theorem minor310Cell20Weight14Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (342081281/5000000000 : ℝ)≤minorWeight p (51087/50000 : ℝ) (65887/50000 : ℝ) (65887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (51087/50000:ℚ))
    (RatInterval.point_contains (65887/50000:ℚ)) (RatInterval.point_contains (65887/50000:ℚ))
  have h0 : (((342081281/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight14Corner1.range
    (RatInterval.point (51087/50000:ℚ)) (RatInterval.point (65887/50000:ℚ))
    (RatInterval.point (65887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight14Corner2 : MinorBoxPowers := ⟨⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(10707854439867,10708775657207),(10707854439867,10708775657207)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(14204329806589,14221238765679),(14204329806589,14221238765679)⟩,⟨(198076029988168,198214707305555),(198382899901221,198521864095407)⟩⟩
private theorem minor310Cell20Weight14Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (342081281/5000000000 : ℝ)≤minorWeight p (65887/50000 : ℝ) (51087/50000 : ℝ) (65887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65887/50000:ℚ))
    (RatInterval.point_contains (51087/50000:ℚ)) (RatInterval.point_contains (65887/50000:ℚ))
  have h0 : (((342081281/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight14Corner2.range
    (RatInterval.point (65887/50000:ℚ)) (RatInterval.point (51087/50000:ℚ))
    (RatInterval.point (65887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight14Corner3 : MinorBoxPowers := ⟨⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(24046869066556,24073423587928),(24046869066556,24073423587928)⟩,⟨(19177772427855,19220151146495),(19177772427855,19220151146495)⟩,⟨(279570747246672,279789078063073),(280091310696262,280310170265796)⟩⟩
private theorem minor310Cell20Weight14Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (342081281/5000000000 : ℝ)≤minorWeight p (65887/50000 : ℝ) (65887/50000 : ℝ) (65887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65887/50000:ℚ))
    (RatInterval.point_contains (65887/50000:ℚ)) (RatInterval.point_contains (65887/50000:ℚ))
  have h0 : (((342081281/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight14Corner3.range
    (RatInterval.point (65887/50000:ℚ)) (RatInterval.point (65887/50000:ℚ))
    (RatInterval.point (65887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight14 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(51087/50000:ℚ), (65887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(51087/50000:ℚ), (65887/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(51087/50000:ℚ), (65887/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (342081281/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(51087/50000:ℚ), (65887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight14Corner0Sound p hp) (minor310Cell20Weight14Corner1Sound p hp) (minor310Cell20Weight14Corner2Sound p hp) (minor310Cell20Weight14Corner3Sound p hp)


private def minor310Cell20Weight15Corner0 : MinorBoxPowers := ⟨⟨(4097032093558,4101627474011),(4097032093558,4101627474011)⟩,⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(6669242510050,6678375679644),(6669242510050,6678375679644)⟩,⟨(44801697689301,44817447887445),(44830963898475,44846731249353)⟩⟩
private theorem minor310Cell20Weight15Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1340663937/10000000000 : ℝ)≤minorWeight p (113339/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (113339/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1340663937/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight15Corner0.range
    (RatInterval.point (113339/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight15Corner1 : MinorBoxPowers := ⟨⟨(4097032093558,4101627474011),(4097032093558,4101627474011)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(7688741776500,7695571890048),(7688741776500,7695571890048)⟩,⟨(57291792958324,57315237472631),(57326787266242,57350254308514)⟩⟩
private theorem minor310Cell20Weight15Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1340663937/10000000000 : ℝ)≤minorWeight p (113339/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (113339/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1340663937/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight15Corner1.range
    (RatInterval.point (113339/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight15Corner2 : MinorBoxPowers := ⟨⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(8256835420034,8262180205953),(8256835420034,8262180205953)⟩,⟨(55096137691507,55118178882216),(55122276762694,55144334540732)⟩⟩
private theorem minor310Cell20Weight15Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1340663937/10000000000 : ℝ)≤minorWeight p (135739/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (135739/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1340663937/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight15Corner2.range
    (RatInterval.point (135739/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight15Corner3 : MinorBoxPowers := ⟨⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(9519023388344,9520608721855),(9519023388344,9520608721855)⟩,⟨(68604493301796,68635465911489),(68635921900036,68666916069955)⟩⟩
private theorem minor310Cell20Weight15Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1340663937/10000000000 : ℝ)≤minorWeight p (135739/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (135739/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((1340663937/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight15Corner3.range
    (RatInterval.point (135739/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight15 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(113339/150000:ℚ), (135739/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1340663937/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight15Corner0Sound p hp) (minor310Cell20Weight15Corner1Sound p hp) (minor310Cell20Weight15Corner2Sound p hp) (minor310Cell20Weight15Corner3Sound p hp)


private def minor310Cell20Weight16Corner0 : MinorBoxPowers := ⟨⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(8637076322840,8641352761857),(8637076322840,8641352761857)⟩,⟨(42817502543267,42832100429508),(42838740239624,42853350347132)⟩⟩
private theorem minor310Cell20Weight16Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (417747931/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (135739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135739/150000:ℚ))
  have h0 : (((417747931/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight16Corner1 : MinorBoxPowers := ⟨⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(9957390130913,9957533777087),(9957390130913,9957533777087)⟩,⟨(55096137691507,55118178882216),(55122276762694,55144334540732)⟩⟩
private theorem minor310Cell20Weight16Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (417747931/2500000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (135739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135739/150000:ℚ))
  have h0 : (((417747931/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight16Corner2 : MinorBoxPowers := ⟨⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(8211813658685,8213846347366),(8211813658685,8213846347366)⟩,⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(9957390130913,9957533777087),(9957390130913,9957533777087)⟩,⟨(55096137691507,55118178882216),(55122276762694,55144334540732)⟩⟩
private theorem minor310Cell20Weight16Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (417747931/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (135739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (135739/150000:ℚ))
  have h0 : (((417747931/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (135739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight16Corner3 : MinorBoxPowers := ⟨⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(12035735957855,12038541521570),(12035735957855,12038541521570)⟩,⟨(7275402451478,7278310323128),(7275402451478,7278310323128)⟩,⟨(11474184847478,11479534800109),(11474184847478,11479534800109)⟩,⟨(68604493301796,68635465911489),(68635921900036,68666916069955)⟩⟩
private theorem minor310Cell20Weight16Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (417747931/2500000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (135739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (135739/150000:ℚ))
  have h0 : (((417747931/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (135739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight16 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(113339/150000:ℚ), (135739/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (417747931/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(113339/150000:ℚ), (135739/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight16Corner0Sound p hp) (minor310Cell20Weight16Corner1Sound p hp) (minor310Cell20Weight16Corner2Sound p hp) (minor310Cell20Weight16Corner3Sound p hp)


private theorem minor310Cell20Weight17First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (45661/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (45661/150000 : ℝ)
  have h2 : (⟨(45661/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45661/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(227461/9765625000:ℚ), (227711113587/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5261/150000:ℚ) (232920064,236062498)) (right:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(74442673305799/10000000000000:ℚ), (14926177013189/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) (right:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74442906225863/10000000000000:ℚ), (18714649044883/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(43921314673259/5000000000000:ℚ), (44316288938283/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28328792073/1250000000000:ℚ), (227711113587/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) (right:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(947314806921/10000000000000:ℚ), (952743299249/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(86889886047269/10000000000000:ℚ), (17537052613929/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (86889886047269/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight17Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((45661/150000 : ℝ)^p+(47/25 : ℝ)^p) (45661/150000 : ℝ) := by
  let v0 : ℝ := (45661/150000 : ℝ)
  have h0 : (⟨(45661/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45661/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(28328792073/1250000000000:ℚ), (227711113587/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) (right:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(74442673305799/10000000000000:ℚ), (14926177013189/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) (right:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74669303642383/10000000000000:ℚ), (18714649044883/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(88109778298011/10000000000000:ℚ), (44316288938283/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(947314806921/10000000000000:ℚ), (952743299249/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(43578517499381/5000000000000:ℚ), (17537052613929/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (43578517499381/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight17Data : MinorBoxPowers := ⟨⟨(226630336584,227711113587),(226630336584,227711113587)⟩,⟨(226630336584,227711113587),(226630336584,227711113587)⟩,⟨(74442673305799,74630885065945),(74442673305799,74630885065945)⟩,⟨(598162867591,603881626869),(598162867591,603881626869)⟩,⟨(297803373891822,298040356749137),(299080380752317,299318679998423)⟩⟩

private theorem minor310Cell20Weight17 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(2534733/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight17First p hp y hy)
  have boundY : minorWeight p (45661/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (45661/150000 : ℝ) (45661/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (45661/150000 : ℝ) y,minorWeight_swap p (45661/150000 : ℝ) (45661/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(45661/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (45661/150000:ℚ)) (RatInterval.point_contains (45661/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell20Weight17Data.range (RatInterval.point (45661/150000:ℚ)) (RatInterval.point (45661/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((2534733/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight18First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(5261/150000 : ℝ)^p) (45661/150000 : ℝ) := by
  let v0 : ℝ := (5261/150000 : ℝ)
  have h0 : (⟨(5261/150000:ℚ), (5261/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5261/150000:ℚ)
  let v2 : ℝ := (45661/150000 : ℝ)
  have h2 : (⟨(45661/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45661/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(74442673305799/10000000000000:ℚ), (3419033868463/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) (right:=powerIntervalFromScaled (53/25:ℚ) (109080730514644,109409083790816)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(227461/9765625000:ℚ), (118031249/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5261/150000:ℚ) (232920064,236062498)) (right:=powerIntervalFromScaled (5261/150000:ℚ) (232920064,236062498)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74442906225863/10000000000000:ℚ), (54704659926657/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(43921314673259/5000000000000:ℚ), (32385158676581/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(28328792073/1250000000000:ℚ), (227711113587/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) (right:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(947314806921/10000000000000:ℚ), (952743299249/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(86889886047269/10000000000000:ℚ), (128593319899403/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (86889886047269/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight18Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((45661/150000 : ℝ)^p+(5261/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (45661/150000 : ℝ)
  have h0 : (⟨(45661/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (45661/150000:ℚ)
  let v2 : ℝ := (5261/150000 : ℝ)
  have h2 : (⟨(5261/150000:ℚ), (5261/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (5261/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(28328792073/1250000000000:ℚ), (227711113587/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) (right:=powerIntervalFromScaled (45661/150000:ℚ) (226630336584,227711113587)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(227461/9765625000:ℚ), (118031249/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (5261/150000:ℚ) (232920064,236062498)) (right:=powerIntervalFromScaled (5261/150000:ℚ) (232920064,236062498)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(28357907081/1250000000000:ℚ), (45589435217/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(66924660711/2500000000000:ℚ), (53977891297/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(74442673305799/10000000000000:ℚ), (14926177013189/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) (right:=powerIntervalFromScaled (47/25:ℚ) (74442673305799,74630885065945)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(311170374418239/10000000000000:ℚ), (156127811557957/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-31198792447307/1000000000000:ℚ), (-155450242480877/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-155450242480877/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight18Data : MinorBoxPowers := ⟨⟨(226630336584,227711113587),(226630336584,227711113587)⟩,⟨(74442673305799,74630885065945),(74442673305799,74630885065945)⟩,⟨(232920064,236062498),(232920064,236062498)⟩,⟨(5164313738814,5175855823707),(5164313738814,5175855823707)⟩,⟨(296287614914322,296523036935778),(297554757630458,297791484353614)⟩⟩

private theorem minor310Cell20Weight18 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(5261/150000 : ℝ)^p) : minorWeight p x y z≤(174690253/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(5261/150000:ℚ), (45661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(5261/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight18First p hp y hy)
  have boundY : minorWeight p (45661/150000 : ℝ) y (5261/150000 : ℝ)≤minorWeight p (45661/150000 : ℝ) (47/25 : ℝ) (5261/150000 : ℝ) := by
    rw [minorWeight_swap p (45661/150000 : ℝ) y,minorWeight_swap p (45661/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(45661/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (45661/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (5261/150000:ℚ))
  have exactUpper : ((minor310Cell20Weight18Data.range (RatInterval.point (45661/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (5261/150000:ℚ))).hi:ℝ)≤
      (((174690253/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight19Corner0 : MinorBoxPowers := ⟨⟨(9227726148368,9228657922505),(9227726148368,9228657922505)⟩,⟨(9227726148368,9228657922505),(9227726148368,9228657922505)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(9419769536717,9421671964383),(9419769536717,9421671964383)⟩,⟨(127685398679595,127761645069710),(127852945034759,127929330792821)⟩⟩
private theorem minor310Cell20Weight19Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (616163661/10000000000 : ℝ)≤minorWeight p (146261/150000 : ℝ) (146261/150000 : ℝ) (204661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (146261/150000:ℚ))
    (RatInterval.point_contains (146261/150000:ℚ)) (RatInterval.point_contains (204661/150000:ℚ))
  have h0 : (((616163661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight19Corner0.range
    (RatInterval.point (146261/150000:ℚ)) (RatInterval.point (146261/150000:ℚ))
    (RatInterval.point (204661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight19Corner1 : MinorBoxPowers := ⟨⟨(9227726148368,9228657922505),(9227726148368,9228657922505)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(14005470796481,14021472893748),(14005470796481,14021472893748)⟩,⟨(222193131431518,222354681457467),(222596312633157,222758250452612)⟩⟩
private theorem minor310Cell20Weight19Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (616163661/10000000000 : ℝ)≤minorWeight p (146261/150000 : ℝ) (204661/150000 : ℝ) (204661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (146261/150000:ℚ))
    (RatInterval.point_contains (204661/150000:ℚ)) (RatInterval.point_contains (204661/150000:ℚ))
  have h0 : (((616163661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight19Corner1.range
    (RatInterval.point (146261/150000:ℚ)) (RatInterval.point (204661/150000:ℚ))
    (RatInterval.point (204661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight19Corner2 : MinorBoxPowers := ⟨⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(9227726148368,9228657922505),(9227726148368,9228657922505)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(14005470796481,14021472893748),(14005470796481,14021472893748)⟩,⟨(222193131431518,222354681457467),(222596312633157,222758250452612)⟩⟩
private theorem minor310Cell20Weight19Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (616163661/10000000000 : ℝ)≤minorWeight p (204661/150000 : ℝ) (146261/150000 : ℝ) (204661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (204661/150000:ℚ))
    (RatInterval.point_contains (146261/150000:ℚ)) (RatInterval.point_contains (204661/150000:ℚ))
  have h0 : (((616163661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight19Corner2.range
    (RatInterval.point (204661/150000:ℚ)) (RatInterval.point (146261/150000:ℚ))
    (RatInterval.point (204661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight19Corner3 : MinorBoxPowers := ⟨⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(26860951220623,26894356878190),(26860951220623,26894356878190)⟩,⟨(20819363375490,20871179633825),(20819363375490,20871179633825)⟩,⟨(336901793233128,337179638074956),(337608313619717,337886907038082)⟩⟩
private theorem minor310Cell20Weight19Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (616163661/10000000000 : ℝ)≤minorWeight p (204661/150000 : ℝ) (204661/150000 : ℝ) (204661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (204661/150000:ℚ))
    (RatInterval.point_contains (204661/150000:ℚ)) (RatInterval.point_contains (204661/150000:ℚ))
  have h0 : (((616163661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight19Corner3.range
    (RatInterval.point (204661/150000:ℚ)) (RatInterval.point (204661/150000:ℚ))
    (RatInterval.point (204661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight19 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(146261/150000:ℚ), (204661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(146261/150000:ℚ), (204661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(146261/150000:ℚ), (204661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (616163661/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(146261/150000:ℚ), (204661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight19Corner0Sound p hp) (minor310Cell20Weight19Corner1Sound p hp) (minor310Cell20Weight19Corner2Sound p hp) (minor310Cell20Weight19Corner3Sound p hp)


private def minor310Cell20Weight20Corner0 : MinorBoxPowers := ⟨⟨(3816160799123,3820782013407),(3816160799123,3820782013407)⟩,⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(6372880836931,6382588209712),(6372880836931,6382588209712)⟩,⟨(44365604637824,44381099777460),(44398655748933,44414170184147)⟩⟩
private theorem minor310Cell20Weight20Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (316222219/2500000000 : ℝ)≤minorWeight p (110839/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (110839/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((316222219/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight20Corner0.range
    (RatInterval.point (110839/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight20Corner1 : MinorBoxPowers := ⟨⟨(3816160799123,3820782013407),(3816160799123,3820782013407)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(7613977831835,7620993106887),(7613977831835,7620993106887)⟩,⟨(60127897463688,60153183746347),(60169522308500,60194835859686)⟩⟩
private theorem minor310Cell20Weight20Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (316222219/2500000000 : ℝ)≤minorWeight p (110839/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (110839/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((316222219/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight20Corner1.range
    (RatInterval.point (110839/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight20Corner2 : MinorBoxPowers := ⟨⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(8278018101501,8283304898415),(8278018101501,8283304898415)⟩,⟨(57051127976323,57074417695895),(57080540800506,57103849425535)⟩⟩
private theorem minor310Cell20Weight20Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (316222219/2500000000 : ℝ)≤minorWeight p (138239/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (138239/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((316222219/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight20Corner2.range
    (RatInterval.point (138239/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight20Corner3 : MinorBoxPowers := ⟨⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(9890134137000,9890503265902),(9890134137000,9890503265902)⟩,⟨(74362665544201,74397643143692),(74400030841248,74435034780100)⟩⟩
private theorem minor310Cell20Weight20Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (316222219/2500000000 : ℝ)≤minorWeight p (138239/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (138239/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((316222219/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight20Corner3.range
    (RatInterval.point (138239/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight20 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(110839/150000:ℚ), (138239/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (316222219/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight20Corner0Sound p hp) (minor310Cell20Weight20Corner1Sound p hp) (minor310Cell20Weight20Corner2Sound p hp) (minor310Cell20Weight20Corner3Sound p hp)


private def minor310Cell20Weight21Corner0 : MinorBoxPowers := ⟨⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(8314260414880,8319447572775),(8314260414880,8319447572775)⟩,⟨(41652438274236,41666369541533),(41674680566523,41688624489384)⟩⟩
private theorem minor310Cell20Weight21Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (199184983/1250000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (138239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138239/150000:ℚ))
  have h0 : (((199184983/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight21Corner1 : MinorBoxPowers := ⟨⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(9933434518366,9933658654142),(9933434518366,9933658654142)⟩,⟨(57051127976323,57074417695895),(57080540800506,57103849425535)⟩⟩
private theorem minor310Cell20Weight21Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (199184983/1250000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (138239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138239/150000:ℚ))
  have h0 : (((199184983/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight21Corner2 : MinorBoxPowers := ⟨⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(7801808337407,7804241680821),(7801808337407,7804241680821)⟩,⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(9933434518366,9933658654142),(9933434518366,9933658654142)⟩,⟨(57051127976323,57074417695895),(57080540800506,57103849425535)⟩⟩
private theorem minor310Cell20Weight21Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (199184983/1250000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (138239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (138239/150000:ℚ))
  have h0 : (((199184983/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (138239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight21Corner3 : MinorBoxPowers := ⟨⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(12585744654202,12589386018391),(12585744654202,12589386018391)⟩,⟨(7710689395974,7713208156148),(7710689395974,7713208156148)⟩,⟨(11861072913049,11867937303731),(11861072913049,11867937303731)⟩,⟨(74362665544201,74397643143692),(74400030841248,74435034780100)⟩⟩
private theorem minor310Cell20Weight21Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (199184983/1250000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (138239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (138239/150000:ℚ))
  have h0 : (((199184983/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (138239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight21 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(110839/150000:ℚ), (138239/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (199184983/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(110839/150000:ℚ), (138239/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight21Corner0Sound p hp) (minor310Cell20Weight21Corner1Sound p hp) (minor310Cell20Weight21Corner2Sound p hp) (minor310Cell20Weight21Corner3Sound p hp)


private theorem minor310Cell20Weight22First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (50411/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (50411/150000 : ℝ)
  have h2 : (⟨(50411/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50411/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(69487/5000000000000:ℚ), (311932258921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (511/150000:ℚ) (138974,142172)) (right:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(35365198548617/5000000000000:ℚ), (3545233035821/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) (right:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4420649827263/625000000000:ℚ), (71216592975341/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3338474749549/400000000000:ℚ), (21080111520701/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(310574665737/10000000000000:ℚ), (311932258921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) (right:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64910105139/500000000000:ℚ), (652562285663/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82156744167399/10000000000000:ℚ), (10377780497503/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82156744167399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight22Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((50411/150000 : ℝ)^p+(37/20 : ℝ)^p) (50411/150000 : ℝ) := by
  let v0 : ℝ := (50411/150000 : ℝ)
  have h0 : (⟨(50411/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50411/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(310574665737/10000000000000:ℚ), (311932258921/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) (right:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(35365198548617/5000000000000:ℚ), (3545233035821/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) (right:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71040971762971/10000000000000:ℚ), (71216592975341/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16765669336061/2000000000000:ℚ), (21080111520701/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(64910105139/500000000000:ℚ), (652562285663/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(82523222108979/10000000000000:ℚ), (10377780497503/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (82523222108979/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight22Data : MinorBoxPowers := ⟨⟨(310574665737,311932258921),(310574665737,311932258921)⟩,⟨(310574665737,311932258921),(310574665737,311932258921)⟩,⟨(70730397097234,70904660716420),(70730397097234,70904660716420)⟩,⟨(756128902156,762753776126),(756128902156,762753776126)⟩,⟨(274435907540116,274649034986575),(275584234218867,275798523375698)⟩⟩

private theorem minor310Cell20Weight22 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(27793513/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight22First p hp y hy)
  have boundY : minorWeight p (50411/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (50411/150000 : ℝ) (50411/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (50411/150000 : ℝ) y,minorWeight_swap p (50411/150000 : ℝ) (50411/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(50411/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (50411/150000:ℚ)) (RatInterval.point_contains (50411/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell20Weight22Data.range (RatInterval.point (50411/150000:ℚ)) (RatInterval.point (50411/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((27793513/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight23First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(511/150000 : ℝ)^p) (50411/150000 : ℝ) := by
  let v0 : ℝ := (511/150000 : ℝ)
  have h0 : (⟨(511/150000:ℚ), (511/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (511/150000:ℚ)
  let v2 : ℝ := (50411/150000 : ℝ)
  have h2 : (⟨(50411/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50411/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(35365198548617/5000000000000:ℚ), (114415287540699/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) (right:=powerIntervalFromScaled (43/20:ℚ) (114065498425562,114415287540699)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(69487/5000000000000:ℚ), (35543/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (511/150000:ℚ) (138974,142172)) (right:=powerIntervalFromScaled (511/150000:ℚ) (138974,142172)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(4420649827263/625000000000:ℚ), (114415287682871/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3338474749549/400000000000:ℚ), (3386692515413/250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(310574665737/10000000000000:ℚ), (311932258921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) (right:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64910105139/500000000000:ℚ), (652562285663/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82156744167399/10000000000000:ℚ), (6708474925687/500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82156744167399/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight23Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((50411/150000 : ℝ)^p+(511/150000 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (50411/150000 : ℝ)
  have h0 : (⟨(50411/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50411/150000:ℚ)
  let v2 : ℝ := (511/150000 : ℝ)
  have h2 : (⟨(511/150000:ℚ), (511/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (511/150000:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(310574665737/10000000000000:ℚ), (311932258921/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) (right:=powerIntervalFromScaled (50411/150000:ℚ) (310574665737,311932258921)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(69487/5000000000000:ℚ), (35543/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (511/150000:ℚ) (138974,142172)) (right:=powerIntervalFromScaled (511/150000:ℚ) (138974,142172)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(310574804711/10000000000000:ℚ), (311932401093/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(183239134779/5000000000000:ℚ), (73865592579/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(35365198548617/5000000000000:ℚ), (3545233035821/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) (right:=powerIntervalFromScaled (37/20:ℚ) (70730397097234,70904660716420)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(147826529933219/5000000000000:ℚ), (148332550218751/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-37037327770993/1250000000000:ℚ), (-295283731903543/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-295283731903543/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight23Data : MinorBoxPowers := ⟨⟨(310574665737,311932258921),(310574665737,311932258921)⟩,⟨(70730397097234,70904660716420),(70730397097234,70904660716420)⟩,⟨(138974,142172),(138974,142172)⟩,⟨(5696777347148,5707616998321),(5696777347148,5707616998321)⟩,⟨(272425462020555,272636558307277),(273561574165971,273773817844438)⟩⟩

private theorem minor310Cell20Weight23 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(511/150000 : ℝ)^p) : minorWeight p x y z≤(26188893/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(511/150000:ℚ), (50411/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(511/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight23First p hp y hy)
  have boundY : minorWeight p (50411/150000 : ℝ) y (511/150000 : ℝ)≤minorWeight p (50411/150000 : ℝ) (37/20 : ℝ) (511/150000 : ℝ) := by
    rw [minorWeight_swap p (50411/150000 : ℝ) y,minorWeight_swap p (50411/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(50411/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (50411/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (511/150000:ℚ))
  have exactUpper : ((minor310Cell20Weight23Data.range (RatInterval.point (50411/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (511/150000:ℚ))).hi:ℝ)≤
      (((26188893/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell20Weight24Corner0 : MinorBoxPowers := ⟨⟨(7893663141715,7896009026678),(7893663141715,7896009026678)⟩,⟨(7893663141715,7896009026678),(7893663141715,7896009026678)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(8386952374099,8391938081909),(8386952374099,8391938081909)⟩,⟨(129417906991552,129495596990221),(129637144942821,129715018010321)⟩⟩
private theorem minor310Cell20Weight24Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (546250649/10000000000 : ℝ)≤minorWeight p (139261/150000 : ℝ) (139261/150000 : ℝ) (211661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (139261/150000:ℚ))
    (RatInterval.point_contains (139261/150000:ℚ)) (RatInterval.point_contains (211661/150000:ℚ))
  have h0 : (((546250649/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight24Corner0.range
    (RatInterval.point (139261/150000:ℚ)) (RatInterval.point (139261/150000:ℚ))
    (RatInterval.point (211661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight24Corner1 : MinorBoxPowers := ⟨⟨(7893663141715,7896009026678),(7893663141715,7896009026678)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(13753069739452,13767934670248),(13753069739452,13767934670248)⟩,⟨(251051770537560,251241493443570),(251581896399169,251772144404280)⟩⟩
private theorem minor310Cell20Weight24Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (546250649/10000000000 : ℝ)≤minorWeight p (139261/150000 : ℝ) (211661/150000 : ℝ) (211661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (139261/150000:ℚ))
    (RatInterval.point_contains (211661/150000:ℚ)) (RatInterval.point_contains (211661/150000:ℚ))
  have h0 : (((546250649/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight24Corner1.range
    (RatInterval.point (139261/150000:ℚ)) (RatInterval.point (211661/150000:ℚ))
    (RatInterval.point (211661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight24Corner2 : MinorBoxPowers := ⟨⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(7893663141715,7896009026678),(7893663141715,7896009026678)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(13753069739452,13767934670248),(13753069739452,13767934670248)⟩,⟨(251051770537560,251241493443570),(251581896399169,251772144404280)⟩⟩
private theorem minor310Cell20Weight24Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (546250649/10000000000 : ℝ)≤minorWeight p (211661/150000 : ℝ) (139261/150000 : ℝ) (211661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (211661/150000:ℚ))
    (RatInterval.point_contains (139261/150000:ℚ)) (RatInterval.point_contains (211661/150000:ℚ))
  have h0 : (((546250649/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight24Corner2.range
    (RatInterval.point (211661/150000:ℚ)) (RatInterval.point (139261/150000:ℚ))
    (RatInterval.point (211661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight24Corner3 : MinorBoxPowers := ⟨⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(29892874509713,29934077402055),(29892874509713,29934077402055)⟩,⟨(22539123312414,22601299808205),(22539123312414,22601299808205)⟩,⟨(403450401846644,403800189898544),(404388164542762,404738985866617)⟩⟩
private theorem minor310Cell20Weight24Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (546250649/10000000000 : ℝ)≤minorWeight p (211661/150000 : ℝ) (211661/150000 : ℝ) (211661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (211661/150000:ℚ))
    (RatInterval.point_contains (211661/150000:ℚ)) (RatInterval.point_contains (211661/150000:ℚ))
  have h0 : (((546250649/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight24Corner3.range
    (RatInterval.point (211661/150000:ℚ)) (RatInterval.point (211661/150000:ℚ))
    (RatInterval.point (211661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight24 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(139261/150000:ℚ), (211661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(139261/150000:ℚ), (211661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(139261/150000:ℚ), (211661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (546250649/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(139261/150000:ℚ), (211661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight24Corner0Sound p hp) (minor310Cell20Weight24Corner1Sound p hp) (minor310Cell20Weight24Corner2Sound p hp) (minor310Cell20Weight24Corner3Sound p hp)


private def minor310Cell20Weight25Corner0 : MinorBoxPowers := ⟨⟨(3548790046242,3553411733716),(3548790046242,3553411733716)⟩,⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(6084125834703,6094347974925),(6084125834703,6094347974925)⟩,⟨(44069057724955,44084379996310),(44105886497838,44121230212675)⟩⟩
private theorem minor310Cell20Weight25Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (14885141/125000000 : ℝ)≤minorWeight p (36113/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36113/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((14885141/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight25Corner0.range
    (RatInterval.point (36113/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight25Corner1 : MinorBoxPowers := ⟨⟨(3548790046242,3553411733716),(3548790046242,3553411733716)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(7533662368694,7540873797052),(7533662368694,7540873797052)⟩,⟨(63188763372204,63216072556218),(63237614606934,63264956362849)⟩⟩
private theorem minor310Cell20Weight25Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (14885141/125000000 : ℝ)≤minorWeight p (36113/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36113/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((14885141/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight25Corner1.range
    (RatInterval.point (36113/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight25Corner2 : MinorBoxPowers := ⟨⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(8293458569938,8298702982438),(8293458569938,8298702982438)⟩,⟨(59203165506507,59227847746652),(59235863181153,59260566722223)⟩⟩
private theorem minor310Cell20Weight25Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (14885141/125000000 : ℝ)≤minorWeight p (46913/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (46913/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((14885141/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight25Corner2.range
    (RatInterval.point (46913/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight25Corner3 : MinorBoxPowers := ⟨⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(10268444159614,10269366287316),(10268444159614,10269366287316)⟩,⟨(80510869939501,80550239173765),(80554774513279,80594175514794)⟩⟩
private theorem minor310Cell20Weight25Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (14885141/125000000 : ℝ)≤minorWeight p (46913/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (46913/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((14885141/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight25Corner3.range
    (RatInterval.point (46913/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight25 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36113/50000:ℚ), (46913/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (14885141/125000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight25Corner0Sound p hp) (minor310Cell20Weight25Corner1Sound p hp) (minor310Cell20Weight25Corner2Sound p hp) (minor310Cell20Weight25Corner3Sound p hp)


private def minor310Cell20Weight26Corner0 : MinorBoxPowers := ⟨⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(7998527034227,8004564083532),(7998527034227,8004564083532)⟩,⟨(40637730989716,40651087888177),(40660600061748,40673969840209)⟩⟩
private theorem minor310Cell20Weight26Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1520627633/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (46913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46913/50000:ℚ))
  have h0 : (((1520627633/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight26Corner1 : MinorBoxPowers := ⟨⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(9904167625699,9904489832659),(9904167625699,9904489832659)⟩,⟨(59203165506507,59227847746652),(59235863181153,59260566722223)⟩⟩
private theorem minor310Cell20Weight26Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1520627633/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (46913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46913/50000:ℚ))
  have h0 : (((1520627633/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight26Corner2 : MinorBoxPowers := ⟨⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(7406069669058,7408864081965),(7406069669058,7408864081965)⟩,⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(9904167625699,9904489832659),(9904167625699,9904489832659)⟩,⟨(59203165506507,59227847746652),(59235863181153,59260566722223)⟩⟩
private theorem minor310Cell20Weight26Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1520627633/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (46913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (46913/50000:ℚ))
  have h0 : (((1520627633/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (46913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight26Corner3 : MinorBoxPowers := ⟨⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(13152740856279,13157275529437),(13152740856279,13157275529437)⟩,⟨(8163512735954,8165593984544),(8163512735954,8165593984544)⟩,⟨(12255373037372,12263825069066),(12255373037372,12263825069066)⟩,⟨(80510869939501,80550239173765),(80554774513279,80594175514794)⟩⟩
private theorem minor310Cell20Weight26Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1520627633/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (46913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (46913/50000:ℚ))
  have h0 : (((1520627633/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (46913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight26 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36113/50000:ℚ), (46913/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1520627633/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36113/50000:ℚ), (46913/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight26Corner0Sound p hp) (minor310Cell20Weight26Corner1Sound p hp) (minor310Cell20Weight26Corner2Sound p hp) (minor310Cell20Weight26Corner3Sound p hp)


private theorem minor310Cell20Weight27First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (18387/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (18387/50000 : ℝ)
  have h2 : (⟨(18387/50000:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18387/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (83071101243/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2685882472577/400000000000:ℚ), (6730809504881/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) (right:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2685882472577/400000000000:ℚ), (2708938022201/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79233532941021/10000000000000:ℚ), (1603691309143/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206848387627/5000000000000:ℚ), (83071101243/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) (right:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1729252520561/10000000000000:ℚ), (434461859501/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(77495685503017/10000000000000:ℚ), (78455312936589/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (77495685503017/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight27Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((18387/50000 : ℝ)^p+(91/50 : ℝ)^p) (18387/50000 : ℝ) := by
  let v0 : ℝ := (18387/50000 : ℝ)
  have h0 : (⟨(18387/50000:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18387/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(206848387627/5000000000000:ℚ), (83071101243/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) (right:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(2685882472577/400000000000:ℚ), (6730809504881/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) (right:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67560758589679/10000000000000:ℚ), (2708938022201/400000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79721695135821/10000000000000:ℚ), (1603691309143/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1729252520561/10000000000000:ℚ), (434461859501/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(77983847697817/10000000000000:ℚ), (78455312936589/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (77983847697817/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight27Data : MinorBoxPowers := ⟨⟨(413696775254,415355506215),(413696775254,415355506215)⟩,⟨(413696775254,415355506215),(413696775254,415355506215)⟩,⟨(67147061814425,67308095048810),(67147061814425,67308095048810)⟩,⟨(935838233563,943357827380),(935838233563,943357827380)⟩,⟨(252899243825653,253090797820460),(253930747300049,254123325029311)⟩⟩

private theorem minor310Cell20Weight27 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(18650863/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight27First p hp y hy)
  have boundY : minorWeight p (18387/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (18387/50000 : ℝ) (18387/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (18387/50000 : ℝ) y,minorWeight_swap p (18387/50000 : ℝ) (18387/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(18387/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (18387/50000:ℚ)) (RatInterval.point_contains (18387/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell20Weight27Data.range (RatInterval.point (18387/50000:ℚ)) (RatInterval.point (18387/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((18650863/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight28First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (18387/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (18387/50000 : ℝ)
  have h2 : (⟨(18387/50000:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18387/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2685882472577/400000000000:ℚ), (23915280074081/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) (right:=powerIntervalFromScaled (109/50:ℚ) (119204225308409,119576400370405)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(2685882472577/400000000000:ℚ), (119576400370407/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(79233532941021/10000000000000:ℚ), (70789229019281/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206848387627/5000000000000:ℚ), (83071101243/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) (right:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1729252520561/10000000000000:ℚ), (434461859501/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(77495685503017/10000000000000:ℚ), (139849205518001/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (77495685503017/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight28Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((18387/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (18387/50000 : ℝ)
  have h0 : (⟨(18387/50000:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (18387/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(206848387627/5000000000000:ℚ), (83071101243/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) (right:=powerIntervalFromScaled (18387/50000:ℚ) (413696775254,415355506215)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(206848387627/5000000000000:ℚ), (415355506217/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(488162194799/10000000000000:ℚ), (491780919361/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(2685882472577/400000000000:ℚ), (6730809504881/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) (right:=powerIntervalFromScaled (91/50:ℚ) (67147061814425,67308095048810)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(35084339798037/1250000000000:ℚ), (140808534842111/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-281128907489423/10000000000000:ℚ), (-56036587492987/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-56036587492987/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight28Data : MinorBoxPowers := ⟨⟨(413696775254,415355506215),(413696775254,415355506215)⟩,⟨(67147061814425,67308095048810),(67147061814425,67308095048810)⟩,⟨(0,2),(0,2)⟩,⟨(6216199091137,6226191388917),(6216199091137,6226191388917)⟩,⟨(250310350893693,250499339850983),(251327176093702,251517171761073)⟩⟩

private theorem minor310Cell20Weight28 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(248738871/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (18387/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight28First p hp y hy)
  have boundY : minorWeight p (18387/50000 : ℝ) y (0 : ℝ)≤minorWeight p (18387/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (18387/50000 : ℝ) y,minorWeight_swap p (18387/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(18387/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (18387/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight28Data.range (RatInterval.point (18387/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((248738871/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight29Corner0 : MinorBoxPowers := ⟨⟨(6698295282449,6701668268973),(6698295282449,6701668268973)⟩,⟨(6698295282449,6701668268973),(6698295282449,6701668268973)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(7422776868410,7430254362031),(7422776868410,7430254362031)⟩,⟨(133589103788640,133670291607643),(133863791744976,133945210990542)⟩⟩
private theorem minor310Cell20Weight29Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (469996039/10000000000 : ℝ)≤minorWeight p (44087/50000 : ℝ) (44087/50000 : ℝ) (72887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (44087/50000:ℚ))
    (RatInterval.point_contains (44087/50000:ℚ)) (RatInterval.point_contains (72887/50000:ℚ))
  have h0 : (((469996039/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight29Corner0.range
    (RatInterval.point (44087/50000:ℚ)) (RatInterval.point (44087/50000:ℚ))
    (RatInterval.point (72887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight29Corner1 : MinorBoxPowers := ⟨⟨(6698295282449,6701668268973),(6698295282449,6701668268973)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(13447585812274,13461095542812),(13447585812274,13461095542812)⟩,⟨(285215207426690,285439283551244),(285896486961512,286121258320767)⟩⟩
private theorem minor310Cell20Weight29Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (469996039/10000000000 : ℝ)≤minorWeight p (44087/50000 : ℝ) (72887/50000 : ℝ) (72887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (44087/50000:ℚ))
    (RatInterval.point_contains (72887/50000:ℚ)) (RatInterval.point_contains (72887/50000:ℚ))
  have h0 : (((469996039/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight29Corner1.range
    (RatInterval.point (44087/50000:ℚ)) (RatInterval.point (72887/50000:ℚ))
    (RatInterval.point (72887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight29Corner2 : MinorBoxPowers := ⟨⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(6698295282449,6701668268973),(6698295282449,6701668268973)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(13447585812274,13461095542812),(13447585812274,13461095542812)⟩,⟨(285215207426690,285439283551244),(285896486961512,286121258320767)⟩⟩
private theorem minor310Cell20Weight29Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (469996039/10000000000 : ℝ)≤minorWeight p (72887/50000 : ℝ) (44087/50000 : ℝ) (72887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72887/50000:ℚ))
    (RatInterval.point_contains (44087/50000:ℚ)) (RatInterval.point_contains (72887/50000:ℚ))
  have h0 : (((469996039/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight29Corner2.range
    (RatInterval.point (72887/50000:ℚ)) (RatInterval.point (44087/50000:ℚ))
    (RatInterval.point (72887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight29Corner3 : MinorBoxPowers := ⟨⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(33151457385902,33201472528471),(33151457385902,33201472528471)⟩,⟨(24338004510671,24411496724872),(24338004510671,24411496724872)⟩,⟨(480318770524222,480754853336969),(481540825114753,481978304485158)⟩⟩
private theorem minor310Cell20Weight29Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (469996039/10000000000 : ℝ)≤minorWeight p (72887/50000 : ℝ) (72887/50000 : ℝ) (72887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72887/50000:ℚ))
    (RatInterval.point_contains (72887/50000:ℚ)) (RatInterval.point_contains (72887/50000:ℚ))
  have h0 : (((469996039/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight29Corner3.range
    (RatInterval.point (72887/50000:ℚ)) (RatInterval.point (72887/50000:ℚ))
    (RatInterval.point (72887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight29 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(44087/50000:ℚ), (72887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44087/50000:ℚ), (72887/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44087/50000:ℚ), (72887/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (469996039/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(44087/50000:ℚ), (72887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight29Corner0Sound p hp) (minor310Cell20Weight29Corner1Sound p hp) (minor310Cell20Weight29Corner2Sound p hp) (minor310Cell20Weight29Corner3Sound p hp)


private def minor310Cell20Weight30Corner0 : MinorBoxPowers := ⟨⟨(3294560055979,3299158728651),(3294560055979,3299158728651)⟩,⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(5802925097677,5813604118478),(5802925097677,5813604118478)⟩,⟨(43909841536389,43925071187556),(43950472162016,43965725436225)⟩⟩
private theorem minor310Cell20Weight30Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (13984739/125000000 : ℝ)≤minorWeight p (105839/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105839/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((13984739/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight30Corner0.range
    (RatInterval.point (105839/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight30Corner1 : MinorBoxPowers := ⟨⟨(3294560055979,3299158728651),(3294560055979,3299158728651)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(7447824393980,7455242272228),(7447824393980,7455242272228)⟩,⟨(66484704419629,66514230715475),(66541434429081,66570999227107)⟩⟩
private theorem minor310Cell20Weight30Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (13984739/125000000 : ℝ)≤minorWeight p (105839/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105839/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((13984739/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight30Corner1.range
    (RatInterval.point (105839/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight30Corner2 : MinorBoxPowers := ⟨⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(8303151823274,8308369578091),(8303151823274,8308369578091)⟩,⟨(61560976467652,61587205421115),(61596978517026,61623231253943)⟩⟩
private theorem minor310Cell20Weight30Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (13984739/125000000 : ℝ)≤minorWeight p (143239/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (143239/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((13984739/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight30Corner2.range
    (RatInterval.point (143239/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight30Corner3 : MinorBoxPowers := ⟨⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(10654476436569,10656766312747),(10654476436569,10656766312747)⟩,⟨(87069309912459,87113485120743),(87120396615093,87164609725900)⟩⟩
private theorem minor310Cell20Weight30Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (13984739/125000000 : ℝ)≤minorWeight p (143239/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (143239/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((13984739/125000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight30Corner3.range
    (RatInterval.point (143239/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight30 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105839/150000:ℚ), (143239/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (13984739/125000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight30Corner0Sound p hp) (minor310Cell20Weight30Corner1Sound p hp) (minor310Cell20Weight30Corner2Sound p hp) (minor310Cell20Weight30Corner3Sound p hp)


private def minor310Cell20Weight31Corner0 : MinorBoxPowers := ⟨⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(7689833695716,7696661086791),(7689833695716,7696661086791)⟩,⟨(39768769787753,39781639533774),(39791905992674,39804788651920)⟩⟩
private theorem minor310Cell20Weight31Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (181511773/1250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (143239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143239/150000:ℚ))
  have h0 : (((181511773/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight31Corner1 : MinorBoxPowers := ⟨⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(9869596801712,9870034477732),(9869596801712,9870034477732)⟩,⟨(61560976467652,61587205421115),(61596978517026,61623231253943)⟩⟩
private theorem minor310Cell20Weight31Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (181511773/1250000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (143239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143239/150000:ℚ))
  have h0 : (((181511773/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight31Corner2 : MinorBoxPowers := ⟨⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(7024324146599,7027441715187),(7024324146599,7027441715187)⟩,⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(9869596801712,9870034477732),(9869596801712,9870034477732)⟩,⟨(61560976467652,61587205421115),(61596978517026,61623231253943)⟩⟩
private theorem minor310Cell20Weight31Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (181511773/1250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (143239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (143239/150000:ℚ))
  have h0 : (((181511773/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (143239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight31Corner3 : MinorBoxPowers := ⟨⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(13737004613635,13742492012656),(13737004613635,13742492012656)⟩,⟨(8634248582028,8635841600369),(8634248582028,8635841600369)⟩,⟨(12657122288881,12667236364637),(12657122288881,12667236364637)⟩,⟨(87069309912459,87113485120743),(87120396615093,87164609725900)⟩⟩
private theorem minor310Cell20Weight31Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (181511773/1250000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (143239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (143239/150000:ℚ))
  have h0 : (((181511773/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (143239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight31 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105839/150000:ℚ), (143239/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (181511773/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105839/150000:ℚ), (143239/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight31Corner0Sound p hp) (minor310Cell20Weight31Corner1Sound p hp) (minor310Cell20Weight31Corner2Sound p hp) (minor310Cell20Weight31Corner3Sound p hp)


private theorem minor310Cell20Weight32First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (59911/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (59911/150000 : ℝ)
  have h2 : (⟨(59911/150000:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59911/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (67516620759/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15922550947977/2500000000000:ℚ), (63838702367091/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) (right:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15922550947977/2500000000000:ℚ), (64378835333163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75154440474451/10000000000000:ℚ), (15244908206893/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(67269214851/1250000000000:ℚ), (67516620759/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) (right:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2249482544617/10000000000000:ℚ), (1129958165023/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14578904828881/2000000000000:ℚ), (9246882311231/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14578904828881/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight32Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((59911/150000 : ℝ)^p+(179/100 : ℝ)^p) (59911/150000 : ℝ) := by
  let v0 : ℝ := (59911/150000 : ℝ)
  have h0 : (⟨(59911/150000:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59911/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(67269214851/1250000000000:ℚ), (67516620759/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) (right:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15922550947977/2500000000000:ℚ), (63838702367091/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) (right:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(16057089377679/2500000000000:ℚ), (64378835333163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(18947365465661/2500000000000:ℚ), (15244908206893/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2249482544617/10000000000000:ℚ), (1129958165023/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(36764772766299/5000000000000:ℚ), (9246882311231/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (36764772766299/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight32Data : MinorBoxPowers := ⟨⟨(538153718808,540132966072),(538153718808,540132966072)⟩,⟨(538153718808,540132966072),(538153718808,540132966072)⟩,⟨(63690203791908,63838702367091),(63690203791908,63838702367091)⟩,⟨(1138024083942,1146410435355),(1138024083942,1146410435355)⟩,⟨(233109159986332,233281269003734),(234034804559935,234207814542839)⟩⟩

private theorem minor310Cell20Weight32 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(393433/80000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight32First p hp y hy)
  have boundY : minorWeight p (59911/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (59911/150000 : ℝ) (59911/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (59911/150000 : ℝ) y,minorWeight_swap p (59911/150000 : ℝ) (59911/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(59911/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (59911/150000:ℚ)) (RatInterval.point_contains (59911/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell20Weight32Data.range (RatInterval.point (59911/150000:ℚ)) (RatInterval.point (59911/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((393433/80000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight33First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (59911/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (59911/150000 : ℝ)
  have h2 : (⟨(59911/150000:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59911/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15922550947977/2500000000000:ℚ), (124894984779783/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) (right:=powerIntervalFromScaled (221/100:ℚ) (124499449272181,124894984779783)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15922550947977/2500000000000:ℚ), (24978996955957/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(75154440474451/10000000000000:ℚ), (73937830989633/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(67269214851/1250000000000:ℚ), (67516620759/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) (right:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2249482544617/10000000000000:ℚ), (1129958165023/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(14578904828881/2000000000000:ℚ), (145626179434649/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (14578904828881/2000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight33Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((59911/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (59911/150000 : ℝ)
  have h0 : (⟨(59911/150000:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (59911/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67269214851/1250000000000:ℚ), (67516620759/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) (right:=powerIntervalFromScaled (59911/150000:ℚ) (538153718808,540132966072)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(67269214851/1250000000000:ℚ), (270066483037/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(635021388193/10000000000000:ℚ), (79939678979/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15922550947977/2500000000000:ℚ), (63838702367091/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) (right:=powerIntervalFromScaled (179/100:ℚ) (63690203791908,63838702367091)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(10649002074007/400000000000:ℚ), (267101130703909/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-66616527328929/2500000000000:ℚ), (-265585534418343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-265585534418343/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight33Data : MinorBoxPowers := ⟨⟨(538153718808,540132966072),(538153718808,540132966072)⟩,⟨(63690203791908,63838702367091),(63690203791908,63838702367091)⟩,⟨(0,2),(0,2)⟩,⟨(6721306732281,6730334384116),(6721306732281,6730334384116)⟩,⟨(229853694548020,230022641768077),(230762107624123,230931936038303)⟩⟩

private theorem minor310Cell20Weight33 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(146404747/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (59911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight33First p hp y hy)
  have boundY : minorWeight p (59911/150000 : ℝ) y (0 : ℝ)≤minorWeight p (59911/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (59911/150000 : ℝ) y,minorWeight_swap p (59911/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(59911/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (59911/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight33Data.range (RatInterval.point (59911/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((146404747/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight34Corner0 : MinorBoxPowers := ⟨⟨(5633407602759,5637470432529),(5633407602759,5637470432529)⟩,⟨(5633407602759,5637470432529),(5633407602759,5637470432529)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(6525952214009,6535368679395),(6525952214009,6535368679395)⟩,⟨(140254984742527,140341825386563),(140590857455259,140677984924265)⟩⟩
private theorem minor310Cell20Weight34Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (3132789/78125000 : ℝ)≤minorWeight p (125261/150000 : ℝ) (125261/150000 : ℝ) (225661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (125261/150000:ℚ))
    (RatInterval.point_contains (125261/150000:ℚ)) (RatInterval.point_contains (225661/150000:ℚ))
  have h0 : (((3132789/78125000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight34Corner0.range
    (RatInterval.point (125261/150000:ℚ)) (RatInterval.point (125261/150000:ℚ))
    (RatInterval.point (225661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight34Corner1 : MinorBoxPowers := ⟨⟨(5633407602759,5637470432529),(5633407602759,5637470432529)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(13089589905363,13101541590710),(13089589905363,13101541590710)⟩,⟨(325298492128421,325564093256878),(326159630151204,326426136651641)⟩⟩
private theorem minor310Cell20Weight34Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (3132789/78125000 : ℝ)≤minorWeight p (125261/150000 : ℝ) (225661/150000 : ℝ) (225661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (125261/150000:ℚ))
    (RatInterval.point_contains (225661/150000:ℚ)) (RatInterval.point_contains (225661/150000:ℚ))
  have h0 : (((3132789/78125000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight34Corner1.range
    (RatInterval.point (125261/150000:ℚ)) (RatInterval.point (225661/150000:ℚ))
    (RatInterval.point (225661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight34Corner2 : MinorBoxPowers := ⟨⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(5633407602759,5637470432529),(5633407602759,5637470432529)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(13089589905363,13101541590710),(13089589905363,13101541590710)⟩,⟨(325298492128421,325564093256878),(326159630151204,326426136651641)⟩⟩
private theorem minor310Cell20Weight34Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (3132789/78125000 : ℝ)≤minorWeight p (225661/150000 : ℝ) (125261/150000 : ℝ) (225661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (225661/150000:ℚ))
    (RatInterval.point_contains (125261/150000:ℚ)) (RatInterval.point_contains (225661/150000:ℚ))
  have h0 : (((3132789/78125000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight34Corner2.range
    (RatInterval.point (225661/150000:ℚ)) (RatInterval.point (125261/150000:ℚ))
    (RatInterval.point (225661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight34Corner3 : MinorBoxPowers := ⟨⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(36645570969989,36705483889822),(36645570969989,36705483889822)⟩,⟨(26216939287736,26302735052911),(26216939287736,26302735052911)⟩,⟨(568698542565890,569237399611996),(570266600291121,570807311491538)⟩⟩
private theorem minor310Cell20Weight34Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (3132789/78125000 : ℝ)≤minorWeight p (225661/150000 : ℝ) (225661/150000 : ℝ) (225661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (225661/150000:ℚ))
    (RatInterval.point_contains (225661/150000:ℚ)) (RatInterval.point_contains (225661/150000:ℚ))
  have h0 : (((3132789/78125000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight34Corner3.range
    (RatInterval.point (225661/150000:ℚ)) (RatInterval.point (225661/150000:ℚ))
    (RatInterval.point (225661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight34 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(125261/150000:ℚ), (225661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(125261/150000:ℚ), (225661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(125261/150000:ℚ), (225661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (3132789/78125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(125261/150000:ℚ), (225661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight34Corner0Sound p hp) (minor310Cell20Weight34Corner1Sound p hp) (minor310Cell20Weight34Corner2Sound p hp) (minor310Cell20Weight34Corner3Sound p hp)


private def minor310Cell20Weight35Corner0 : MinorBoxPowers := ⟨⟨(3053112573992,3057666575682),(3053112573992,3057666575682)⟩,⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(5529225605742,5540305179971),(5529225605742,5540305179971)⟩,⟨(43886275489765,43901491443442),(43930763094756,43946004908820)⟩⟩
private theorem minor310Cell20Weight35Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (65567027/625000000 : ℝ)≤minorWeight p (103339/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (103339/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((65567027/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight35Corner0.range
    (RatInterval.point (103339/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight35Corner1 : MinorBoxPowers := ⟨⟨(3053112573992,3057666575682),(3053112573992,3057666575682)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(7356495363316,7364129236038),(7356495363316,7364129236038)⟩,⟨(70026490456801,70058441922382),(70091811181379,70123807775349)⟩⟩
private theorem minor310Cell20Weight35Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (65567027/625000000 : ℝ)≤minorWeight p (103339/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (103339/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((65567027/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight35Corner1.range
    (RatInterval.point (103339/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight35Corner2 : MinorBoxPowers := ⟨⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(8307094727500,8312301627917),(8307094727500,8312301627917)⟩,⟨(64133875346474,64161816254334),(64173209048278,64201176318381)⟩⟩
private theorem minor310Cell20Weight35Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (65567027/625000000 : ℝ)≤minorWeight p (145739/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145739/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((65567027/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight35Corner2.range
    (RatInterval.point (145739/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight35Corner3 : MinorBoxPowers := ⟨⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(11048644695276,11052380243271),(11048644695276,11052380243271)⟩,⟨(94058918541558,94108343148475),(94117872237066,94167341651258)⟩⟩
private theorem minor310Cell20Weight35Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (65567027/625000000 : ℝ)≤minorWeight p (145739/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145739/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((65567027/625000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight35Corner3.range
    (RatInterval.point (145739/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight35 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(103339/150000:ℚ), (145739/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (65567027/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight35Corner0Sound p hp) (minor310Cell20Weight35Corner1Sound p hp) (minor310Cell20Weight35Corner2Sound p hp) (minor310Cell20Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell20Weight36Corner0 : MinorBoxPowers := ⟨⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(7388137469215,7395696938143),(7388137469215,7395696938143)⟩,⟨(39041500688426,39053966135666),(39064559183810,39077037401122)⟩⟩
private theorem minor310Cell20Weight36Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (173445979/1250000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (145739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145739/150000:ℚ))
  have h0 : (((173445979/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight36Corner1 : MinorBoxPowers := ⟨⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(9829730763630,9830301088819),(9829730763630,9830301088819)⟩,⟨(64133875346474,64161816254334),(64173209048278,64201176318381)⟩⟩
private theorem minor310Cell20Weight36Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (173445979/1250000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (145739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145739/150000:ℚ))
  have h0 : (((173445979/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight36Corner2 : MinorBoxPowers := ⟨⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(6656299091334,6659703550288),(6656299091334,6659703550288)⟩,⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(9829730763630,9830301088819),(9829730763630,9830301088819)⟩,⟨(64133875346474,64161816254334),(64173209048278,64201176318381)⟩⟩
private theorem minor310Cell20Weight36Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (173445979/1250000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (145739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (145739/150000:ℚ))
  have h0 : (((173445979/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (145739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight36Corner3 : MinorBoxPowers := ⟨⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(14338816670422,14345318140889),(14338816670422,14345318140889)⟩,⟨(9123274276235,9124325992860),(9123274276235,9124325992860)⟩,⟨(13066357410944,13078209127550),(13066357410944,13078209127550)⟩,⟨(94058918541558,94108343148475),(94117872237066,94167341651258)⟩⟩
private theorem minor310Cell20Weight36Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (173445979/1250000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (145739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (145739/150000:ℚ))
  have h0 : (((173445979/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (145739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight36 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(103339/150000:ℚ), (145739/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (173445979/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(103339/150000:ℚ), (145739/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight36Corner0Sound p hp) (minor310Cell20Weight36Corner1Sound p hp) (minor310Cell20Weight36Corner2Sound p hp) (minor310Cell20Weight36Corner3Sound p hp)


private theorem minor310Cell20Weight37First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (64661/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (64661/150000 : ℝ)
  have h2 : (⟨(64661/150000:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64661/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (688450439723/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(60357366663733/10000000000000:ℚ), (756175056293/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) (right:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60357366663733/10000000000000:ℚ), (61182454943163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17805423165801/2500000000000:ℚ), (14488005330541/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(343068537097/5000000000000:ℚ), (688450439723/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) (right:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(286805297013/1000000000000:ℚ), (1440238319901/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(34170608011701/5000000000000:ℚ), (2782878947303/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (34170608011701/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight37Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((64661/150000 : ℝ)^p+(44/25 : ℝ)^p) (64661/150000 : ℝ) := by
  let v0 : ℝ := (64661/150000 : ℝ)
  have h0 : (⟨(64661/150000:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64661/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(343068537097/5000000000000:ℚ), (688450439723/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) (right:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(60357366663733/10000000000000:ℚ), (756175056293/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) (right:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61043503737927/10000000000000:ℚ), (61182454943163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72031334410753/10000000000000:ℚ), (14488005330541/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(286805297013/1000000000000:ℚ), (1440238319901/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(69150857770951/10000000000000:ℚ), (2782878947303/400000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (69150857770951/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight37Data : MinorBoxPowers := ⟨⟨(686137074194,688450439723),(686137074194,688450439723)⟩,⟨(686137074194,688450439723),(686137074194,688450439723)⟩,⟨(60357366663733,60494004503440),(60357366663733,60494004503440)⟩,⟨(1363380699131,1372589689593),(1363380699131,1372589689593)⟩,⟨(214983218125517,215137862688480),(215813111275877,215968547834819)⟩⟩

private theorem minor310Cell20Weight37 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(12769273/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight37First p hp y hy)
  have boundY : minorWeight p (64661/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (64661/150000 : ℝ) (64661/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (64661/150000 : ℝ) y,minorWeight_swap p (64661/150000 : ℝ) (64661/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(64661/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (64661/150000:ℚ)) (RatInterval.point_contains (64661/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell20Weight37Data.range (RatInterval.point (64661/150000:ℚ)) (RatInterval.point (64661/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((12769273/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight38First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (64661/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (64661/150000 : ℝ)
  have h2 : (⟨(64661/150000:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64661/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(60357366663733/10000000000000:ℚ), (32593402441447/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) (right:=powerIntervalFromScaled (56/25:ℚ) (129953714721071,130373609765788)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(60357366663733/10000000000000:ℚ), (13037360976579/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17805423165801/2500000000000:ℚ), (19295294245337/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(343068537097/5000000000000:ℚ), (688450439723/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) (right:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(286805297013/1000000000000:ℚ), (1440238319901/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(34170608011701/5000000000000:ℚ), (75747150496283/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (34170608011701/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight38Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((64661/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (64661/150000 : ℝ)
  have h0 : (⟨(64661/150000:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (64661/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(343068537097/5000000000000:ℚ), (688450439723/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) (right:=powerIntervalFromScaled (64661/150000:ℚ) (686137074194,688450439723)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(343068537097/5000000000000:ℚ), (27538017589/400000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(202410436887/2500000000000:ℚ), (163025064127/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(60357366663733/10000000000000:ℚ), (756175056293/125000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) (right:=powerIntervalFromScaled (44/25:ℚ) (60357366663733,60494004503440)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(252293792654403/10000000000000:ℚ), (253106914842393/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-50459454618969/2000000000000:ℚ), (-31434833416721/1250000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-31434833416721/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight38Data : MinorBoxPowers := ⟨⟨(686137074194,688450439723),(686137074194,688450439723)⟩,⟨(60357366663733,60494004503440),(60357366663733,60494004503440)⟩,⟨(0,2),(0,2)⟩,⟨(7211001227233,7218971282561),(7211001227233,7218971282561)⟩,⟨(210970860514546,211121686598555),(211780928829543,211932524407607)⟩⟩

private theorem minor310Cell20Weight38 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(85544649/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (64661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight38First p hp y hy)
  have boundY : minorWeight p (64661/150000 : ℝ) y (0 : ℝ)≤minorWeight p (64661/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (64661/150000 : ℝ) y,minorWeight_swap p (64661/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(64661/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (64661/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight38Data.range (RatInterval.point (64661/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((85544649/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight39Corner0 : MinorBoxPowers := ⟨⟨(4690864810465,4695327780409),(4690864810465,4695327780409)⟩,⟨(4690864810465,4695327780409),(4690864810465,4695327780409)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(5695143637209,5705985708812),(5695143637209,5705985708812)⟩,⟨(149521030251497,149615851483819),(149925850935670,150021023962550)⟩⟩
private theorem minor310Cell20Weight39Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (67921761/2000000000 : ℝ)≤minorWeight p (118261/150000 : ℝ) (118261/150000 : ℝ) (232661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (118261/150000:ℚ))
    (RatInterval.point_contains (118261/150000:ℚ)) (RatInterval.point_contains (232661/150000:ℚ))
  have h0 : (((67921761/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight39Corner0.range
    (RatInterval.point (118261/150000:ℚ)) (RatInterval.point (118261/150000:ℚ))
    (RatInterval.point (232661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight39Corner1 : MinorBoxPowers := ⟨⟨(4690864810465,4695327780409),(4690864810465,4695327780409)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(12679773354375,12689982443766),(12679773354375,12689982443766)⟩,⟨(371972825850941,372288234899943),(373047520365008,373364093151212)⟩⟩
private theorem minor310Cell20Weight39Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (67921761/2000000000 : ℝ)≤minorWeight p (118261/150000 : ℝ) (232661/150000 : ℝ) (232661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (118261/150000:ℚ))
    (RatInterval.point_contains (232661/150000:ℚ)) (RatInterval.point_contains (232661/150000:ℚ))
  have h0 : (((67921761/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight39Corner1.range
    (RatInterval.point (118261/150000:ℚ)) (RatInterval.point (232661/150000:ℚ))
    (RatInterval.point (232661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight39Corner2 : MinorBoxPowers := ⟨⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(4690864810465,4695327780409),(4690864810465,4695327780409)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(12679773354375,12689982443766),(12679773354375,12689982443766)⟩,⟨(371972825850941,372288234899943),(373047520365008,373364093151212)⟩⟩
private theorem minor310Cell20Weight39Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (67921761/2000000000 : ℝ)≤minorWeight p (232661/150000 : ℝ) (118261/150000 : ℝ) (232661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (232661/150000:ℚ))
    (RatInterval.point_contains (118261/150000:ℚ)) (RatInterval.point_contains (232661/150000:ℚ))
  have h0 : (((67921761/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight39Corner2.range
    (RatInterval.point (232661/150000:ℚ)) (RatInterval.point (118261/150000:ℚ))
    (RatInterval.point (232661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight39Corner3 : MinorBoxPowers := ⟨⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(40384137664001,40455105959294),(40384137664001,40455105959294)⟩,⟨(28176841044328,28275960130469),(28176841044328,28275960130469)⟩,⟨(669874853450054,670535310806267),(671860245951094,672523127274533)⟩⟩
private theorem minor310Cell20Weight39Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (67921761/2000000000 : ℝ)≤minorWeight p (232661/150000 : ℝ) (232661/150000 : ℝ) (232661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (232661/150000:ℚ))
    (RatInterval.point_contains (232661/150000:ℚ)) (RatInterval.point_contains (232661/150000:ℚ))
  have h0 : (((67921761/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight39Corner3.range
    (RatInterval.point (232661/150000:ℚ)) (RatInterval.point (232661/150000:ℚ))
    (RatInterval.point (232661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight39 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(118261/150000:ℚ), (232661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(118261/150000:ℚ), (232661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(118261/150000:ℚ), (232661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (67921761/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(118261/150000:ℚ), (232661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight39Corner0Sound p hp) (minor310Cell20Weight39Corner1Sound p hp) (minor310Cell20Weight39Corner2Sound p hp) (minor310Cell20Weight39Corner3Sound p hp)


private def minor310Cell20Weight40Corner0 : MinorBoxPowers := ⟨⟨(2824090899860,2828580364717),(2824090899860,2828580364717)⟩,⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(5262973706226,5274399077497),(5262973706226,5274399077497)⟩,⟨(43997202045536,44012482499846),(44045632363986,44060940999725)⟩⟩
private theorem minor310Cell20Weight40Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (122738569/1250000000 : ℝ)≤minorWeight p (33613/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (33613/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((122738569/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight40Corner0.range
    (RatInterval.point (33613/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight40Corner1 : MinorBoxPowers := ⟨⟨(2824090899860,2828580364717),(2824090899860,2828580364717)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(7259709274534,7267567875749),(7259709274534,7267567875749)⟩,⟨(73825340200477,73859939519310),(73900026283015,73934678126616)⟩⟩
private theorem minor310Cell20Weight40Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (122738569/1250000000 : ℝ)≤minorWeight p (33613/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (33613/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((122738569/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight40Corner1.range
    (RatInterval.point (33613/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight40Corner2 : MinorBoxPowers := ⟨⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(8305286009168,8310497889579),(8305286009168,8310497889579)⟩,⟨(66931763466163,66961593484241),(66974463220245,67004322284325)⟩⟩
private theorem minor310Cell20Weight40Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (122738569/1250000000 : ℝ)≤minorWeight p (49413/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (49413/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((122738569/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight40Corner2.range
    (RatInterval.point (49413/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight40Corner3 : MinorBoxPowers := ⟨⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(11450993109613,11456253675960),(11450993109613,11456253675960)⟩,⟨(101501373644359,101556521593692),(101568922988298,101624123484836)⟩⟩
private theorem minor310Cell20Weight40Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (122738569/1250000000 : ℝ)≤minorWeight p (49413/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (49413/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((122738569/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight40Corner3.range
    (RatInterval.point (49413/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight40 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(33613/50000:ℚ), (49413/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (122738569/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight40Corner0Sound p hp) (minor310Cell20Weight40Corner1Sound p hp) (minor310Cell20Weight40Corner2Sound p hp) (minor310Cell20Weight40Corner3Sound p hp)


private def minor310Cell20Weight41Corner0 : MinorBoxPowers := ⟨⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(7093394967386,7101629544022),(7093394967386,7101629544022)⟩,⟨(38452430082135,38464570383232),(38475077463348,38487230226087)⟩⟩
private theorem minor310Cell20Weight41Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (132676321/1000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (49413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49413/50000:ℚ))
  have h0 : (((132676321/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight41Corner1 : MinorBoxPowers := ⟨⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(9784579613565,9785299515882),(9784579613565,9785299515882)⟩,⟨(66931763466163,66961593484241),(66974463220245,67004322284325)⟩⟩
private theorem minor310Cell20Weight41Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (132676321/1000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (49413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49413/50000:ℚ))
  have h0 : (((132676321/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight41Corner2 : MinorBoxPowers := ⟨⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(6301722664225,6305379373538),(6301722664225,6305379373538)⟩,⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(9784579613565,9785299515882),(9784579613565,9785299515882)⟩,⟨(66931763466163,66961593484241),(66974463220245,67004322284325)⟩⟩
private theorem minor310Cell20Weight41Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (132676321/1000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (49413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (49413/50000:ℚ))
  have h0 : (((132676321/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (49413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight41Corner3 : MinorBoxPowers := ⟨⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(14958458457648,14966037293939),(14958458457648,14966037293939)⟩,⟨(9630968374469,9631423331282),(9630968374469,9631423331282)⟩,⟨(13483114829062,13496780970804),(13483114829062,13496780970804)⟩,⟨(101501373644359,101556521593692),(101568922988298,101624123484836)⟩⟩
private theorem minor310Cell20Weight41Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (132676321/1000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (49413/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (49413/50000:ℚ))
  have h0 : (((132676321/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (49413/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight41 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(33613/50000:ℚ), (49413/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (132676321/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(33613/50000:ℚ), (49413/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight41Corner0Sound p hp) (minor310Cell20Weight41Corner1Sound p hp) (minor310Cell20Weight41Corner2Sound p hp) (minor310Cell20Weight41Corner3Sound p hp)


private theorem minor310Cell20Weight42First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (23137/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (23137/50000 : ℝ)
  have h2 : (⟨(23137/50000:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23137/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (431262601817/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1785815670739/312500000000:ℚ), (7158941365131/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) (right:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1785815670739/312500000000:ℚ), (29067028062341/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(131703905717/19531250000:ℚ), (8603840306453/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(429935341927/5000000000000:ℚ), (431262601817/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) (right:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3594259458509/10000000000000:ℚ), (721761090401/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63823594275099/10000000000000:ℚ), (13047292598623/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63823594275099/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight42Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((23137/50000 : ℝ)^p+(173/100 : ℝ)^p) (23137/50000 : ℝ) := by
  let v0 : ℝ := (23137/50000 : ℝ)
  have h0 : (⟨(23137/50000:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23137/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(429935341927/5000000000000:ℚ), (431262601817/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) (right:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1785815670739/312500000000:ℚ), (7158941365131/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) (right:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29002986073751/5000000000000:ℚ), (29067028062341/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(17111761783513/2500000000000:ℚ), (8603840306453/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3594259458509/10000000000000:ℚ), (721761090401/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(64838241682047/10000000000000:ℚ), (13047292598623/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (64838241682047/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight42Data : MinorBoxPowers := ⟨⟨(859870683854,862525203634),(859870683854,862525203634)⟩,⟨(859870683854,862525203634),(859870683854,862525203634)⟩,⟨(57146101463648,57271530921048),(57146101463648,57271530921048)⟩,⟨(1612568292152,1622540028251),(1612568292152,1622540028251)⟩,⟨(198440967065182,198579985555888),(199184396135086,199324110131446)⟩⟩

private theorem minor310Cell20Weight42 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(81764369/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight42First p hp y hy)
  have boundY : minorWeight p (23137/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (23137/50000 : ℝ) (23137/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (23137/50000 : ℝ) y,minorWeight_swap p (23137/50000 : ℝ) (23137/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(23137/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (23137/50000:ℚ)) (RatInterval.point_contains (23137/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell20Weight42Data.range (RatInterval.point (23137/50000:ℚ)) (RatInterval.point (23137/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((81764369/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight43First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (23137/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (23137/50000 : ℝ)
  have h2 : (⟨(23137/50000:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23137/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1785815670739/312500000000:ℚ), (8500928171901/625000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) (right:=powerIntervalFromScaled (227/100:ℚ) (135569572284302,136014850750416)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(1785815670739/312500000000:ℚ), (68007425375209/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(131703905717/19531250000:ℚ), (32208316657699/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(429935341927/5000000000000:ℚ), (431262601817/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) (right:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3594259458509/10000000000000:ℚ), (721761090401/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(63823594275099/10000000000000:ℚ), (78723661914993/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (63823594275099/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight43Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((23137/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (23137/50000 : ℝ)
  have h0 : (⟨(23137/50000:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (23137/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(429935341927/5000000000000:ℚ), (431262601817/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) (right:=powerIntervalFromScaled (23137/50000:ℚ) (859870683854,862525203634)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(429935341927/5000000000000:ℚ), (215631300909/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1014647406947/10000000000000:ℚ), (510614920553/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1785815670739/312500000000:ℚ), (7158941365131/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) (right:=powerIntervalFromScaled (173/100:ℚ) (57146101463648,57271530921048)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(7464709503689/312500000000:ℚ), (47924817074733/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-119304718983359/5000000000000:ℚ), (-118924737138471/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-118924737138471/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight43Data : MinorBoxPowers := ⟨⟨(859870683854,862525203634),(859870683854,862525203634)⟩,⟨(57146101463648,57271530921048),(57146101463648,57271530921048)⟩,⟨(0,2),(0,2)⟩,⟨(7684323576389,7691164700465),(7684323576389,7691164700465)⟩,⟨(193579632780322,193714119529792),(194300653807922,194435810902253)⟩⟩

private theorem minor310Cell20Weight43 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(397312703/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (23137/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight43First p hp y hy)
  have boundY : minorWeight p (23137/50000 : ℝ) y (0 : ℝ)≤minorWeight p (23137/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (23137/50000 : ℝ) y,minorWeight_swap p (23137/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(23137/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (23137/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight43Data.range (RatInterval.point (23137/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((397312703/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight44Corner0 : MinorBoxPowers := ⟨⟨(3862614910650,3867233595097),(3862614910650,3867233595097)⟩,⟨(3862614910650,3867233595097),(3862614910650,3867233595097)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(4928968304855,4940762884688),(4928968304855,4940762884688)⟩,⟨(161537695251717,161643065670805),(162021346046599,162127145551360)⟩⟩
private theorem minor310Cell20Weight44Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (285710919/10000000000 : ℝ)≤minorWeight p (37087/50000 : ℝ) (37087/50000 : ℝ) (79887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37087/50000:ℚ))
    (RatInterval.point_contains (37087/50000:ℚ)) (RatInterval.point_contains (79887/50000:ℚ))
  have h0 : (((285710919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight44Corner0.range
    (RatInterval.point (37087/50000:ℚ)) (RatInterval.point (37087/50000:ℚ))
    (RatInterval.point (79887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight44Corner1 : MinorBoxPowers := ⟨⟨(3862614910650,3867233595097),(3862614910650,3867233595097)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(12218959165494,12227262746352),(12218959165494,12227262746352)⟩,⟨(425964916451684,426339650677170),(427292395909972,427668609853644)⟩⟩
private theorem minor310Cell20Weight44Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (285710919/10000000000 : ℝ)≤minorWeight p (37087/50000 : ℝ) (79887/50000 : ℝ) (79887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37087/50000:ℚ))
    (RatInterval.point_contains (79887/50000:ℚ)) (RatInterval.point_contains (79887/50000:ℚ))
  have h0 : (((285710919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight44Corner1.range
    (RatInterval.point (37087/50000:ℚ)) (RatInterval.point (79887/50000:ℚ))
    (RatInterval.point (79887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight44Corner2 : MinorBoxPowers := ⟨⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(3862614910650,3867233595097),(3862614910650,3867233595097)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(12218959165494,12227262746352),(12218959165494,12227262746352)⟩,⟨(425964916451684,426339650677170),(427292395909972,427668609853644)⟩⟩
private theorem minor310Cell20Weight44Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (285710919/10000000000 : ℝ)≤minorWeight p (79887/50000 : ℝ) (37087/50000 : ℝ) (79887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79887/50000:ℚ))
    (RatInterval.point_contains (37087/50000:ℚ)) (RatInterval.point_contains (79887/50000:ℚ))
  have h0 : (((285710919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight44Corner2.range
    (RatInterval.point (79887/50000:ℚ)) (RatInterval.point (37087/50000:ℚ))
    (RatInterval.point (79887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight44Corner3 : MinorBoxPowers := ⟨⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(44376129842310,44459384708692),(44376129842310,44459384708692)⟩,⟨(30218605217985,30332098934576),(30218605217985,30332098934576)⟩,⟨(785230424067644,786033886541725),(787715125042683,788521713793146)⟩⟩
private theorem minor310Cell20Weight44Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (285710919/10000000000 : ℝ)≤minorWeight p (79887/50000 : ℝ) (79887/50000 : ℝ) (79887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79887/50000:ℚ))
    (RatInterval.point_contains (79887/50000:ℚ)) (RatInterval.point_contains (79887/50000:ℚ))
  have h0 : (((285710919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight44Corner3.range
    (RatInterval.point (79887/50000:ℚ)) (RatInterval.point (79887/50000:ℚ))
    (RatInterval.point (79887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight44 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37087/50000:ℚ), (79887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37087/50000:ℚ), (79887/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37087/50000:ℚ), (79887/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (285710919/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37087/50000:ℚ), (79887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight44Corner0Sound p hp) (minor310Cell20Weight44Corner1Sound p hp) (minor310Cell20Weight44Corner2Sound p hp) (minor310Cell20Weight44Corner3Sound p hp)


private def minor310Cell20Weight45Corner0 : MinorBoxPowers := ⟨⟨(2607139917705,2611546728060),(2607139917705,2611546728060)⟩,⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(5004115094923,5015833088937),(5004115094923,5015833088937)⟩,⟨(44241973717505,44257396731375),(44294462926297,44309916552270)⟩⟩
private theorem minor310Cell20Weight45Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (458723991/5000000000 : ℝ)≤minorWeight p (98339/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98339/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((458723991/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight45Corner0.range
    (RatInterval.point (98339/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight45Corner1 : MinorBoxPowers := ⟨⟨(2607139917705,2611546728060),(2607139917705,2611546728060)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(7157502771612,7165593964259),(7157502771612,7165593964259)⟩,⟨(77892914393674,77930399661184),(77977806444916,78015352483458)⟩⟩
private theorem minor310Cell20Weight45Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (458723991/5000000000 : ℝ)≤minorWeight p (98339/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98339/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((458723991/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight45Corner1.range
    (RatInterval.point (98339/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight45Corner2 : MinorBoxPowers := ⟨⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(8297726252346,8302958932876),(8297726252346,8302958932876)⟩,⟨(69964384687111,69996293258682),(70011976643715,70043918084019)⟩⟩
private theorem minor310Cell20Weight45Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (458723991/5000000000 : ℝ)≤minorWeight p (150739/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (150739/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((458723991/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight45Corner2.range
    (RatInterval.point (150739/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight45Corner3 : MinorBoxPowers := ⟨⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(11861565438873,11868431785175),(11861565438873,11868431785175)⟩,⟨(109418222329714,109479598853016),(109496923079888,109558362212139)⟩⟩
private theorem minor310Cell20Weight45Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (458723991/5000000000 : ℝ)≤minorWeight p (150739/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (150739/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((458723991/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight45Corner3.range
    (RatInterval.point (150739/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight45 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98339/150000:ℚ), (150739/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (458723991/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight45Corner0Sound p hp) (minor310Cell20Weight45Corner1Sound p hp) (minor310Cell20Weight45Corner2Sound p hp) (minor310Cell20Weight45Corner3Sound p hp)


private def minor310Cell20Weight46Corner0 : MinorBoxPowers := ⟨⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(6805562332902,6814416349078),(6805562332902,6814416349078)⟩,⟨(37998047663166,38009938605372),(38021117264781,38033020836694)⟩⟩
private theorem minor310Cell20Weight46Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1269408411/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (150739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150739/150000:ℚ))
  have h0 : (((1269408411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight46Corner1 : MinorBoxPowers := ⟨⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(9734154857778,9735040978258),(9734154857778,9735040978258)⟩,⟨(69964384687111,69996293258682),(70011976643715,70043918084019)⟩⟩
private theorem minor310Cell20Weight46Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1269408411/10000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (150739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150739/150000:ℚ))
  have h0 : (((1269408411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight46Corner2 : MinorBoxPowers := ⟨⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(5960323877558,5964199799070),(5960323877558,5964199799070)⟩,⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(9734154857778,9735040978258),(9734154857778,9735040978258)⟩,⟨(69964384687111,69996293258682),(70011976643715,70043918084019)⟩⟩
private theorem minor310Cell20Weight46Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1269408411/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (150739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (150739/150000:ℚ))
  have h0 : (((1269408411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (150739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight46Corner3 : MinorBoxPowers := ⟨⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(15596212085623,15604933550835),(15596212085623,15604933550835)⟩,⟨(10157510948288,10157710629463),(10157510948288,10157710629463)⟩,⟨(13907430657823,13922989190345),(13907430657823,13922989190345)⟩,⟨(109418222329714,109479598853016),(109496923079888,109558362212139)⟩⟩
private theorem minor310Cell20Weight46Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1269408411/10000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (150739/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (150739/150000:ℚ))
  have h0 : (((1269408411/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (150739/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight46 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98339/150000:ℚ), (150739/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1269408411/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98339/150000:ℚ), (150739/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight46Corner0Sound p hp) (minor310Cell20Weight46Corner1Sound p hp) (minor310Cell20Weight46Corner2Sound p hp) (minor310Cell20Weight46Corner3Sound p hp)


private theorem minor310Cell20Weight47First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (74161/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (74161/150000 : ℝ)
  have h2 : (⟨(74161/150000:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74161/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (532302047007/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(54053966728387/10000000000000:ℚ), (27084409410057/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) (right:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54053966728387/10000000000000:ℚ), (3452088932133/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7972960092437/1250000000000:ℚ), (8174546591291/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1061608700639/10000000000000:ℚ), (532302047007/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) (right:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4437524368671/10000000000000:ℚ), (890860705871/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(59329377210141/10000000000000:ℚ), (60958848361657/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (59329377210141/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight47Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((74161/150000 : ℝ)^p+(17/10 : ℝ)^p) (74161/150000 : ℝ) := by
  let v0 : ℝ := (74161/150000 : ℝ)
  have h0 : (⟨(74161/150000:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74161/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1061608700639/10000000000000:ℚ), (532302047007/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) (right:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(54053966728387/10000000000000:ℚ), (27084409410057/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) (right:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27557787714513/5000000000000:ℚ), (3452088932133/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(10405820641/1600000000:ℚ), (8174546591291/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4437524368671/10000000000000:ℚ), (890860705871/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(12116415095379/2000000000000:ℚ), (60958848361657/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (12116415095379/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight47Data : MinorBoxPowers := ⟨⟨(1061608700639,1064604094014),(1061608700639,1064604094014)⟩,⟨(1061608700639,1064604094014),(1061608700639,1064604094014)⟩,⟨(54053966728387,54168818820114),(54053966728387,54168818820114)⟩,⟨(1886217047040,1896876215329),(1886217047040,1896876215329)⟩,⟨(183404189354064,183529284138672),(184069658682719,184195363727585)⟩⟩

private theorem minor310Cell20Weight47 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(103426003/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight47First p hp y hy)
  have boundY : minorWeight p (74161/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (74161/150000 : ℝ) (74161/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (74161/150000 : ℝ) y,minorWeight_swap p (74161/150000 : ℝ) (74161/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(74161/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (74161/150000:ℚ)) (RatInterval.point_contains (74161/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell20Weight47Data.range (RatInterval.point (74161/150000:ℚ)) (RatInterval.point (74161/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((103426003/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell20Weight48First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (74161/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (74161/150000 : ℝ)
  have h2 : (⟨(74161/150000:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74161/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(54053966728387/10000000000000:ℚ), (141821289510393/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) (right:=powerIntervalFromScaled (23/10:ℚ) (141349578747671,141821289510393)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(54053966728387/10000000000000:ℚ), (28364257902079/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(7972960092437/1250000000000:ℚ), (41979101695077/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1061608700639/10000000000000:ℚ), (532302047007/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) (right:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4437524368671/10000000000000:ℚ), (890860705871/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(59329377210141/10000000000000:ℚ), (163478882411637/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (59329377210141/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight48Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((74161/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (74161/150000 : ℝ)
  have h0 : (⟨(74161/150000:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (74161/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1061608700639/10000000000000:ℚ), (532302047007/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) (right:=powerIntervalFromScaled (74161/150000:ℚ) (1061608700639,1064604094014)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1061608700639/10000000000000:ℚ), (16634438969/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(626349133377/5000000000000:ℚ), (252098249463/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(54053966728387/10000000000000:ℚ), (27084409410057/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) (right:=powerIntervalFromScaled (17/10:ℚ) (54053966728387,54168818820114)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(225945580924657/10000000000000:ℚ), (226642337943357/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-225389639676603/10000000000000:ℚ), (-112342544838671/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-112342544838671/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight48Data : MinorBoxPowers := ⟨⟨(1061608700639,1064604094014),(1061608700639,1064604094014)⟩,⟨(54053966728387,54168818820114),(54053966728387,54168818820114)⟩,⟨(0,2),(0,2)⟩,⟨(8140430179178,8146090351918),(8140430179178,8146090351918)⟩,⟨(177600241388528,177720037977980),(178240779981575,178361159135064)⟩⟩

private theorem minor310Cell20Weight48 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(114668909/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (74161/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight48First p hp y hy)
  have boundY : minorWeight p (74161/150000 : ℝ) y (0 : ℝ)≤minorWeight p (74161/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (74161/150000 : ℝ) y,minorWeight_swap p (74161/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(74161/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (74161/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight48Data.range (RatInterval.point (74161/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((114668909/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight49Corner0 : MinorBoxPowers := ⟨⟨(3140693215746,3145266098517),(3140693215746,3145266098517)⟩,⟨(3140693215746,3145266098517),(3140693215746,3145266098517)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(4225990581092,4238305714635),(4225990581092,4238305714635)⟩,⟨(176495711165865,176614504469233),(177070318681240,177189633720365)⟩⟩
private theorem minor310Cell20Weight49Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (47700201/2000000000 : ℝ)≤minorWeight p (104261/150000 : ℝ) (104261/150000 : ℝ) (246661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (104261/150000:ℚ))
    (RatInterval.point_contains (104261/150000:ℚ)) (RatInterval.point_contains (246661/150000:ℚ))
  have h0 : (((47700201/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight49Corner0.range
    (RatInterval.point (104261/150000:ℚ)) (RatInterval.point (104261/150000:ℚ))
    (RatInterval.point (246661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight49Corner1 : MinorBoxPowers := ⟨⟨(3140693215746,3145266098517),(3140693215746,3145266098517)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(11708116356898,11714376800678),(11708116356898,11714376800678)⟩,⟨(488056577157084,488501514934433),(489682175953018,490128977701975)⟩⟩
private theorem minor310Cell20Weight49Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (47700201/2000000000 : ℝ)≤minorWeight p (104261/150000 : ℝ) (246661/150000 : ℝ) (246661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (104261/150000:ℚ))
    (RatInterval.point_contains (246661/150000:ℚ)) (RatInterval.point_contains (246661/150000:ℚ))
  have h0 : (((47700201/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight49Corner1.range
    (RatInterval.point (104261/150000:ℚ)) (RatInterval.point (246661/150000:ℚ))
    (RatInterval.point (246661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight49Corner2 : MinorBoxPowers := ⟨⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(3140693215746,3145266098517),(3140693215746,3145266098517)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(11708116356898,11714376800678),(11708116356898,11714376800678)⟩,⟨(488056577157084,488501514934433),(489682175953018,490128977701975)⟩⟩
private theorem minor310Cell20Weight49Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (47700201/2000000000 : ℝ)≤minorWeight p (246661/150000 : ℝ) (104261/150000 : ℝ) (246661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (246661/150000:ℚ))
    (RatInterval.point_contains (104261/150000:ℚ)) (RatInterval.point_contains (246661/150000:ℚ))
  have h0 : (((47700201/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight49Corner2.range
    (RatInterval.point (246661/150000:ℚ)) (RatInterval.point (104261/150000:ℚ))
    (RatInterval.point (246661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight49Corner3 : MinorBoxPowers := ⟨⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(48630568614694,48727416339859),(48630568614694,48727416339859)⟩,⟨(32343110161539,32472060974809),(32343110161539,32472060974809)⟩,⟨(916249699938249,917220396952942),(919327411295233,920302092244111)⟩⟩
private theorem minor310Cell20Weight49Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (47700201/2000000000 : ℝ)≤minorWeight p (246661/150000 : ℝ) (246661/150000 : ℝ) (246661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (246661/150000:ℚ))
    (RatInterval.point_contains (246661/150000:ℚ)) (RatInterval.point_contains (246661/150000:ℚ))
  have h0 : (((47700201/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight49Corner3.range
    (RatInterval.point (246661/150000:ℚ)) (RatInterval.point (246661/150000:ℚ))
    (RatInterval.point (246661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight49 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(104261/150000:ℚ), (246661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(104261/150000:ℚ), (246661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(104261/150000:ℚ), (246661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (47700201/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(104261/150000:ℚ), (246661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight49Corner0Sound p hp) (minor310Cell20Weight49Corner1Sound p hp) (minor310Cell20Weight49Corner2Sound p hp) (minor310Cell20Weight49Corner3Sound p hp)


private def minor310Cell20Weight50Corner0 : MinorBoxPowers := ⟨⟨(2401906128187,2406213871699),(2401906128187,2406213871699)⟩,⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(4752594796282,4764553832397),(4752594796282,4764553832397)⟩,⟨(44620438958549,44636083022128),(44677133671735,44692810913913)⟩⟩
private theorem minor310Cell20Weight50Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (855800597/10000000000 : ℝ)≤minorWeight p (95839/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (95839/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((855800597/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight50Corner0.range
    (RatInterval.point (95839/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight50Corner1 : MinorBoxPowers := ⟨⟨(2401906128187,2406213871699),(2401906128187,2406213871699)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(7049915260155,7058245973401),(7049915260155,7058245973401)⟩,⟨(82241309409716,82281934927485),(82337317388100,82378012858526)⟩⟩
private theorem minor310Cell20Weight50Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (855800597/10000000000 : ℝ)≤minorWeight p (95839/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (95839/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((855800597/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight50Corner1.range
    (RatInterval.point (95839/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight50Corner2 : MinorBoxPowers := ⟨⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(8284417900013,8289687141108),(8284417900013,8289687141108)⟩,⟨(73241570888731,73275760269890),(73298062625916,73332291629456)⟩⟩
private theorem minor310Cell20Weight50Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (855800597/10000000000 : ℝ)≤minorWeight p (153239/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (153239/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((855800597/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight50Corner2.range
    (RatInterval.point (153239/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight50Corner3 : MinorBoxPowers := ⟨⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(12280405037429,12288959332385),(12280405037429,12288959332385)⟩,⟨(117831145012608,117899287566354),(117926665889017,117994886093428)⟩⟩
private theorem minor310Cell20Weight50Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (855800597/10000000000 : ℝ)≤minorWeight p (153239/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (153239/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((855800597/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight50Corner3.range
    (RatInterval.point (153239/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight50 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(95839/150000:ℚ), (153239/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (855800597/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight50Corner0Sound p hp) (minor310Cell20Weight50Corner1Sound p hp) (minor310Cell20Weight50Corner2Sound p hp) (minor310Cell20Weight50Corner3Sound p hp)


private def minor310Cell20Weight51Corner0 : MinorBoxPowers := ⟨⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(6524595225060,6534014322972),(6524595225060,6534014322972)⟩,⟨(37675079393391,37686793868848),(37701222309266,37712951044884)⟩⟩
private theorem minor310Cell20Weight51Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1215251031/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (153239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153239/150000:ℚ))
  have h0 : (((1215251031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight51Corner1 : MinorBoxPowers := ⟨⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(9678469428840,9679538086374),(9678469428840,9679538086374)⟩,⟨(73241570888731,73275760269890),(73298062625916,73332291629456)⟩⟩
private theorem minor310Cell20Weight51Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1215251031/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (153239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153239/150000:ℚ))
  have h0 : (((1215251031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight51Corner2 : MinorBoxPowers := ⟨⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(5631832606967,5635896280634),(5631832606967,5635896280634)⟩,⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(9678469428840,9679538086374),(9678469428840,9679538086374)⟩,⟨(73241570888731,73275760269890),(73298062625916,73332291629456)⟩⟩
private theorem minor310Cell20Weight51Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1215251031/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (153239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (153239/150000:ℚ))
  have h0 : (((1215251031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (153239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight51Corner3 : MinorBoxPowers := ⟨⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(16252360336588,16262291682283),(16252360336588,16262291682283)⟩,⟨(10702967323824,10703881974277),(10702967323824,10703881974277)⟩,⟨(14339340707617,14356870771881),(14339340707617,14356870771881)⟩,⟨(117831145012608,117899287566354),(117926665889017,117994886093428)⟩⟩
private theorem minor310Cell20Weight51Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1215251031/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (153239/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (153239/150000:ℚ))
  have h0 : (((1215251031/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (153239/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight51 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(95839/150000:ℚ), (153239/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1215251031/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(95839/150000:ℚ), (153239/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight51Corner0Sound p hp) (minor310Cell20Weight51Corner1Sound p hp) (minor310Cell20Weight51Corner2Sound p hp) (minor310Cell20Weight51Corner3Sound p hp)


private theorem minor310Cell20Weight52First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (78911/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (78911/150000 : ℝ)
  have h2 : (⟨(78911/150000:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78911/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1296961832587/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(51078528604217/10000000000000:ℚ), (25591706623587/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) (right:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51078528604217/10000000000000:ℚ), (52480375079761/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3767041484561/625000000000:ℚ), (31068382047219/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(323408469803/2500000000000:ℚ), (1296961832587/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) (right:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2703694807553/5000000000000:ℚ), (1085297661509/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(54846175445431/10000000000000:ℚ), (14182343619833/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (54846175445431/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight52Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((78911/150000 : ℝ)^p+(167/100 : ℝ)^p) (78911/150000 : ℝ) := by
  let v0 : ℝ := (78911/150000 : ℝ)
  have h0 : (⟨(78911/150000:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78911/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(323408469803/2500000000000:ℚ), (1296961832587/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) (right:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(51078528604217/10000000000000:ℚ), (25591706623587/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) (right:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52372162483429/10000000000000:ℚ), (52480375079761/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(30899575865223/5000000000000:ℚ), (31068382047219/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2703694807553/5000000000000:ℚ), (1085297661509/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(56372663422901/10000000000000:ℚ), (14182343619833/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (56372663422901/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight52Data : MinorBoxPowers := ⟨⟨(1293633879212,1296961832587),(1293633879212,1296961832587)⟩,⟨(1293633879212,1296961832587),(1293633879212,1296961832587)⟩,⟨(51078528604217,51183413247174),(51078528604217,51183413247174)⟩,⟨(2184930413194,2196186611180),(2184930413194,2196186611180)⟩,⟨(169797194179843,169909938081336),(170392462270484,170505741281539)⟩⟩

private theorem minor310Cell20Weight52 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(517367/40000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight52First p hp y hy)
  have boundY : minorWeight p (78911/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (78911/150000 : ℝ) (78911/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (78911/150000 : ℝ) y,minorWeight_swap p (78911/150000 : ℝ) (78911/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(78911/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (78911/150000:ℚ)) (RatInterval.point_contains (78911/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell20Weight52Data.range (RatInterval.point (78911/150000:ℚ)) (RatInterval.point (78911/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((517367/40000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight53First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (78911/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (78911/150000 : ℝ)
  have h2 : (⟨(78911/150000:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78911/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(51078528604217/10000000000000:ℚ), (147795514108553/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) (right:=powerIntervalFromScaled (233/100:ℚ) (147296296986743,147795514108553)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(51078528604217/10000000000000:ℚ), (29559102821711/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(3767041484561/625000000000:ℚ), (17498988870453/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(323408469803/2500000000000:ℚ), (1296961832587/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) (right:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2703694807553/5000000000000:ℚ), (1085297661509/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(54846175445431/10000000000000:ℚ), (10598906193089/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (54846175445431/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight53Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((78911/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (78911/150000 : ℝ)
  have h0 : (⟨(78911/150000:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (78911/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(323408469803/2500000000000:ℚ), (1296961832587/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) (right:=powerIntervalFromScaled (78911/150000:ℚ) (1293633879212,1296961832587)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(323408469803/2500000000000:ℚ), (1296961832589/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(152648797747/1000000000000:ℚ), (767801404893/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(51078528604217/10000000000000:ℚ), (25591706623587/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) (right:=powerIntervalFromScaled (167/100:ℚ) (51078528604217,51183413247174)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(213508249565627/10000000000000:ℚ), (214151401026177/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-212624913048707/10000000000000:ℚ), (-211972646755841/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-211972646755841/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight53Data : MinorBoxPowers := ⟨⟨(1293633879212,1296961832587),(1293633879212,1296961832587)⟩,⟨(51078528604217,51183413247174),(51078528604217,51183413247174)⟩,⟨(0,2),(0,2)⟩,⟨(8578574096371,8583018641003),(8578574096371,8583018641003)⟩,⟨(162955408167235,163062037311709),(163523333400835,163630467594451)⟩⟩

private theorem minor310Cell20Weight53 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(526709653/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (78911/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight53First p hp y hy)
  have boundY : minorWeight p (78911/150000 : ℝ) y (0 : ℝ)≤minorWeight p (78911/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (78911/150000 : ℝ) y,minorWeight_swap p (78911/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(78911/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (78911/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight53Data.range (RatInterval.point (78911/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((526709653/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight54Corner0 : MinorBoxPowers := ⟨⟨(2517226812824,2521592820027),(2517226812824,2521592820027)⟩,⟨(2517226812824,2521592820027),(2517226812824,2521592820027)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(3584716479621,3597162295584),(3584716479621,3597162295584)⟩,⟨(194621423335523,194756878856329),(195301515414468,195437604065853)⟩⟩
private theorem minor310Cell20Weight54Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (183419997/10000000000 : ℝ)≤minorWeight p (97261/150000 : ℝ) (97261/150000 : ℝ) (253661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97261/150000:ℚ))
    (RatInterval.point_contains (97261/150000:ℚ)) (RatInterval.point_contains (253661/150000:ℚ))
  have h0 : (((183419997/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight54Corner0.range
    (RatInterval.point (97261/150000:ℚ)) (RatInterval.point (97261/150000:ℚ))
    (RatInterval.point (253661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight54Corner1 : MinorBoxPowers := ⟨⟨(2517226812824,2521592820027),(2517226812824,2521592820027)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(11148378289784,11152487279009),(11148378289784,11152487279009)⟩,⟨(559084570962272,559612082225080),(561060341544094,561590181337341)⟩⟩
private theorem minor310Cell20Weight54Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (183419997/10000000000 : ℝ)≤minorWeight p (97261/150000 : ℝ) (253661/150000 : ℝ) (253661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97261/150000:ℚ))
    (RatInterval.point_contains (253661/150000:ℚ)) (RatInterval.point_contains (253661/150000:ℚ))
  have h0 : (((183419997/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight54Corner1.range
    (RatInterval.point (97261/150000:ℚ)) (RatInterval.point (253661/150000:ℚ))
    (RatInterval.point (253661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight54Corner2 : MinorBoxPowers := ⟨⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(2517226812824,2521592820027),(2517226812824,2521592820027)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(11148378289784,11152487279009),(11148378289784,11152487279009)⟩,⟨(559084570962272,559612082225080),(561060341544094,561590181337341)⟩⟩
private theorem minor310Cell20Weight54Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (183419997/10000000000 : ℝ)≤minorWeight p (253661/150000 : ℝ) (97261/150000 : ℝ) (253661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (253661/150000:ℚ))
    (RatInterval.point_contains (97261/150000:ℚ)) (RatInterval.point_contains (253661/150000:ℚ))
  have h0 : (((183419997/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight54Corner2.range
    (RatInterval.point (253661/150000:ℚ)) (RatInterval.point (97261/150000:ℚ))
    (RatInterval.point (253661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight54Corner3 : MinorBoxPowers := ⟨⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(53156522655379,53268346083624),(53156522655379,53268346083624)⟩,⟨(34551217954435,34696739118832),(34551217954435,34696739118832)⟩,⟨(1064523035516947,1065688281059700),(1068300339587632,1069470607701350)⟩⟩
private theorem minor310Cell20Weight54Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (183419997/10000000000 : ℝ)≤minorWeight p (253661/150000 : ℝ) (253661/150000 : ℝ) (253661/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (253661/150000:ℚ))
    (RatInterval.point_contains (253661/150000:ℚ)) (RatInterval.point_contains (253661/150000:ℚ))
  have h0 : (((183419997/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight54Corner3.range
    (RatInterval.point (253661/150000:ℚ)) (RatInterval.point (253661/150000:ℚ))
    (RatInterval.point (253661/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight54 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97261/150000:ℚ), (253661/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97261/150000:ℚ), (253661/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97261/150000:ℚ), (253661/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (183419997/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97261/150000:ℚ), (253661/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight54Corner0Sound p hp) (minor310Cell20Weight54Corner1Sound p hp) (minor310Cell20Weight54Corner2Sound p hp) (minor310Cell20Weight54Corner3Sound p hp)


private def minor310Cell20Weight55Corner0 : MinorBoxPowers := ⟨⟨(2208037681973,2212231608060),(2208037681973,2212231608060)⟩,⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(4508357142679,4520507245757),(4508357142679,4520507245757)⟩,⟨(45132927017540,45148871608100),(45194004434797,45209984932950)⟩⟩
private theorem minor310Cell20Weight55Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (398515947/5000000000 : ℝ)≤minorWeight p (31113/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31113/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((398515947/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight55Corner0.range
    (RatInterval.point (31113/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight55Corner1 : MinorBoxPowers := ⟨⟨(2208037681973,2212231608060),(2208037681973,2212231608060)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(6936989035661,6945565199816),(6936989035661,6945565199816)⟩,⟨(86883051324975,86927088402860),(86991158026599,87035275265621)⟩⟩
private theorem minor310Cell20Weight55Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (398515947/5000000000 : ℝ)≤minorWeight p (31113/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31113/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((398515947/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight55Corner1.range
    (RatInterval.point (31113/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight55Corner2 : MinorBoxPowers := ⟨⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(8265365259905,8270686716810),(8265365259905,8270686716810)⟩,⟨(76776604191522,76813292362292),(76842744664511,76879479957060)⟩⟩
private theorem minor310Cell20Weight55Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (398515947/5000000000 : ℝ)≤minorWeight p (51913/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (51913/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((398515947/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight55Corner2.range
    (RatInterval.point (51913/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight55Corner3 : MinorBoxPowers := ⟨⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(12707554864061,12717880675629),(12707554864061,12717880675629)⟩,⟨(126766071861121,126841554458967),(126880276896642,126955854293119)⟩⟩
private theorem minor310Cell20Weight55Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (398515947/5000000000 : ℝ)≤minorWeight p (51913/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (51913/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((398515947/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight55Corner3.range
    (RatInterval.point (51913/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight55 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31113/50000:ℚ), (51913/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (398515947/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight55Corner0Sound p hp) (minor310Cell20Weight55Corner1Sound p hp) (minor310Cell20Weight55Corner2Sound p hp) (minor310Cell20Weight55Corner3Sound p hp)


private def minor310Cell20Weight56Corner0 : MinorBoxPowers := ⟨⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(6250448805785,6260379946542),(6250448805785,6260379946542)⟩,⟨(37483032538125,37494642388500),(37512276669883,37523902437286)⟩⟩
private theorem minor310Cell20Weight56Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1164096021/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (51913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51913/50000:ℚ))
  have h0 : (((1164096021/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight56Corner1 : MinorBoxPowers := ⟨⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(9617537710849,9618804866454),(9617537710849,9618804866454)⟩,⟨(76776604191522,76813292362292),(76842744664511,76879479957060)⟩⟩
private theorem minor310Cell20Weight56Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1164096021/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (51913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51913/50000:ℚ))
  have h0 : (((1164096021/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight56Corner2 : MinorBoxPowers := ⟨⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(5315979603855,5320201123736),(5315979603855,5320201123736)⟩,⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(9617537710849,9618804866454),(9617537710849,9618804866454)⟩,⟨(76776604191522,76813292362292),(76842744664511,76879479957060)⟩⟩
private theorem minor310Cell20Weight56Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1164096021/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (51913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (51913/50000:ℚ))
  have h0 : (((1164096021/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (51913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight56Corner3 : MinorBoxPowers := ⟨⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(16927186657524,16938397143291),(16927186657524,16938397143291)⟩,⟨(11268172069477,11269864506315),(11268172069477,11269864506315)⟩,⟨(14778880491113,14798462397455),(14778880491113,14798462397455)⟩,⟨(126766071861121,126841554458967),(126880276896642,126955854293119)⟩⟩
private theorem minor310Cell20Weight56Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (1164096021/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (51913/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (51913/50000:ℚ))
  have h0 : (((1164096021/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (51913/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight56 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31113/50000:ℚ), (51913/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1164096021/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31113/50000:ℚ), (51913/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight56Corner0Sound p hp) (minor310Cell20Weight56Corner1Sound p hp) (minor310Cell20Weight56Corner2Sound p hp) (minor310Cell20Weight56Corner3Sound p hp)


private theorem minor310Cell20Weight57First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27887/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27887/50000 : ℝ)
  have h2 : (⟨(27887/50000:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27887/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (19523744369/125000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(48217360956891/10000000000000:ℚ), (12078216801981/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) (right:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48217360956891/10000000000000:ℚ), (12468691689361/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56896485929131/10000000000000:ℚ), (29525861920407/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(779128034117/5000000000000:ℚ), (19523744369/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) (right:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3256755182609/5000000000000:ℚ), (816873464399/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50361498213939/10000000000000:ℚ), (13134553368899/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50361498213939/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight57Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27887/50000 : ℝ)^p+(41/25 : ℝ)^p) (27887/50000 : ℝ) := by
  let v0 : ℝ := (27887/50000 : ℝ)
  have h0 : (⟨(27887/50000:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27887/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(779128034117/5000000000000:ℚ), (19523744369/125000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) (right:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(48217360956891/10000000000000:ℚ), (12078216801981/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) (right:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(398204936201/80000000000:ℚ), (12468691689361/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(58735228089647/10000000000000:ℚ), (29525861920407/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(3256755182609/5000000000000:ℚ), (816873464399/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(10440048074891/2000000000000:ℚ), (13134553368899/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (10440048074891/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell20Weight57Data : MinorBoxPowers := ⟨⟨(1558256068234,1561899549520),(1558256068234,1561899549520)⟩,⟨(1558256068234,1561899549520),(1558256068234,1561899549520)⟩,⟨(48217360956891,48312867207924),(48217360956891,48312867207924)⟩,⟨(2509287852969,2521035898704),(2509287852969,2521035898704)⟩,⟨(157547157047034,157649000196755),(158079273361382,158181585495920)⟩⟩

private theorem minor310Cell20Weight57 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(160017861/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight57First p hp y hy)
  have boundY : minorWeight p (27887/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27887/50000 : ℝ) (27887/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27887/50000 : ℝ) y,minorWeight_swap p (27887/50000 : ℝ) (27887/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27887/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell20Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27887/50000:ℚ)) (RatInterval.point_contains (27887/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell20Weight57Data.range (RatInterval.point (27887/50000:ℚ)) (RatInterval.point (27887/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((160017861/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell20Weight58First (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27887/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27887/50000 : ℝ)
  have h2 : (⟨(27887/50000:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27887/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(48217360956891/10000000000000:ℚ), (153940118826847/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) (right:=powerIntervalFromScaled (59/25:ℚ) (153412295901637,153940118826847)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(48217360956891/10000000000000:ℚ), (153940118826849/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(56896485929131/10000000000000:ℚ), (18226510069099/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(779128034117/5000000000000:ℚ), (19523744369/125000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) (right:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(3256755182609/5000000000000:ℚ), (816873464399/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50361498213939/10000000000000:ℚ), (43937897581443/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50361498213939/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell20Weight58Second (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27887/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27887/50000 : ℝ)
  have h0 : (⟨(27887/50000:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27887/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(59/50:ℚ), (148/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(209/50:ℚ), (523/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(779128034117/5000000000000:ℚ), (19523744369/125000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) (right:=powerIntervalFromScaled (27887/50000:ℚ) (1558256068234,1561899549520)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(779128034117/5000000000000:ℚ), (780949774761/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(459685540129/2500000000000:ℚ), (369857813327/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(48217360956891/10000000000000:ℚ), (12078216801981/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) (right:=powerIntervalFromScaled (41/25:ℚ) (48217360956891,48312867207924)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(50387142199951/2500000000000:ℚ), (40428207279591/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-200302294237439/10000000000000:ℚ), (-199699279733169/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-199699279733169/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell20Weight58Data : MinorBoxPowers := ⟨⟨(1558256068234,1561899549520),(1558256068234,1561899549520)⟩,⟨(48217360956891,48312867207924),(48217360956891,48312867207924)⟩,⟨(0,2),(0,2)⟩,⟨(8998090528407,9001300400553),(8998090528407,9001300400553)⟩,⟨(149570407919892,149665272048310),(150072929366935,150168230270469)⟩⟩

private theorem minor310Cell20Weight58 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(601810247/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell20Weight58First p hp y hy)
  have boundY : minorWeight p (27887/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27887/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27887/50000 : ℝ) y,minorWeight_swap p (27887/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27887/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell20Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell20Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27887/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell20Weight58Data.range (RatInterval.point (27887/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((601810247/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell20Weight59Corner0 : MinorBoxPowers := ⟨⟨(1984439574463,1988475497157),(1984439574463,1988475497157)⟩,⟨(1984439574463,1988475497157),(1984439574463,1988475497157)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(3003587109902,3015816832136),(3003587109902,3015816832136)⟩,⟨(216172348291572,216328127915285),(216975037651361,217131584334462)⟩⟩
private theorem minor310Cell20Weight59Corner0Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (138330271/10000000000 : ℝ)≤minorWeight p (30087/50000 : ℝ) (30087/50000 : ℝ) (86887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (30087/50000:ℚ))
    (RatInterval.point_contains (30087/50000:ℚ)) (RatInterval.point_contains (86887/50000:ℚ))
  have h0 : (((138330271/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight59Corner0.range
    (RatInterval.point (30087/50000:ℚ)) (RatInterval.point (30087/50000:ℚ))
    (RatInterval.point (86887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight59Corner1 : MinorBoxPowers := ⟨⟨(1984439574463,1988475497157),(1984439574463,1988475497157)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(10541066230133,10542949268761),(10541066230133,10542949268761)⟩,⟨(639940693461749,640564773919941),(642326053524774,642953020894388)⟩⟩
private theorem minor310Cell20Weight59Corner1Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (138330271/10000000000 : ℝ)≤minorWeight p (30087/50000 : ℝ) (86887/50000 : ℝ) (86887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (30087/50000:ℚ))
    (RatInterval.point_contains (86887/50000:ℚ)) (RatInterval.point_contains (86887/50000:ℚ))
  have h0 : (((138330271/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight59Corner1.range
    (RatInterval.point (30087/50000:ℚ)) (RatInterval.point (86887/50000:ℚ))
    (RatInterval.point (86887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight59Corner2 : MinorBoxPowers := ⟨⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(1984439574463,1988475497157),(1984439574463,1988475497157)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(10541066230133,10542949268761),(10541066230133,10542949268761)⟩,⟨(639940693461749,640564773919941),(642326053524774,642953020894388)⟩⟩
private theorem minor310Cell20Weight59Corner2Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (138330271/10000000000 : ℝ)≤minorWeight p (86887/50000 : ℝ) (30087/50000 : ℝ) (86887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86887/50000:ℚ))
    (RatInterval.point_contains (30087/50000:ℚ)) (RatInterval.point_contains (86887/50000:ℚ))
  have h0 : (((138330271/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight59Corner2.range
    (RatInterval.point (86887/50000:ℚ)) (RatInterval.point (30087/50000:ℚ))
    (RatInterval.point (86887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell20Weight59Corner3 : MinorBoxPowers := ⟨⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(57963107092761,58091367060863),(57963107092761,58091367060863)⟩,⟨(36843775153749,37007010356764),(36843775153749,37007010356764)⟩,⟨(1231750922743768,1233141389686660),(1236348502103969,1237745239855016)⟩⟩
private theorem minor310Cell20Weight59Corner3Sound (p : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p) :
    (138330271/10000000000 : ℝ)≤minorWeight p (86887/50000 : ℝ) (86887/50000 : ℝ) (86887/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell20Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86887/50000:ℚ))
    (RatInterval.point_contains (86887/50000:ℚ)) (RatInterval.point_contains (86887/50000:ℚ))
  have h0 : (((138330271/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell20Weight59Corner3.range
    (RatInterval.point (86887/50000:ℚ)) (RatInterval.point (86887/50000:ℚ))
    (RatInterval.point (86887/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell20Weight59 (p x y z : ℝ) (hp : (⟨(159/50:ℚ), (398/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(30087/50000:ℚ), (86887/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(30087/50000:ℚ), (86887/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(30087/50000:ℚ), (86887/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (138330271/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(159/50 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(30087/50000:ℚ), (86887/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell20Weight59Corner0Sound p hp) (minor310Cell20Weight59Corner1Sound p hp) (minor310Cell20Weight59Corner2Sound p hp) (minor310Cell20Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((120839/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((128239/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (62943899/400000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((120839/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((128239/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1935400791/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((19511/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31411/150000 : ℚ) : ℝ))) (hy : (((19511/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((31411/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(6577067/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((19511/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((31411/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((19511/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((31411/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(19511/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11590403/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((167261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((183661/150000 : ℚ) : ℝ))) (hy : (((167261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((183661/150000 : ℚ) : ℝ))) (hz : (((167261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((183661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (853348969/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((118339/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130739/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (373887777/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((118339/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130739/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (115095191/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((14761/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36161/150000 : ℚ) : ℝ))) (hy : (((14761/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((36161/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(9938897/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((14761/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((36161/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((14761/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((36161/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(14761/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(116656941/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((160261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((190661/150000 : ℚ) : ℝ))) (hy : (((160261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((190661/150000 : ℚ) : ℝ))) (hz : (((160261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((190661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (381269397/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((38613/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((44413/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (28354327/200000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((38613/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((44413/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1753536409/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((3337/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13637/50000 : ℚ) : ℝ))) (hy : (((3337/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13637/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7211359/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((3337/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13637/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((3337/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13637/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3337/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(143864993/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((51087/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65887/50000 : ℚ) : ℝ))) (hy : (((51087/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65887/50000 : ℚ) : ℝ))) (hz : (((51087/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65887/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (342081281/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((113339/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((135739/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1340663937/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((113339/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((135739/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (417747931/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((5261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45661/150000 : ℚ) : ℝ))) (hy : (((5261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((45661/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2534733/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((5261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45661/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((5261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(5261/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(174690253/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((146261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((204661/150000 : ℚ) : ℝ))) (hy : (((146261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((204661/150000 : ℚ) : ℝ))) (hz : (((146261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((204661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (616163661/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((110839/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((138239/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (316222219/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((110839/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((138239/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (199184983/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((511/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50411/150000 : ℚ) : ℝ))) (hy : (((511/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((50411/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27793513/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((511/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50411/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((511/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50411/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(511/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(26188893/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((139261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((211661/150000 : ℚ) : ℝ))) (hy : (((139261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((211661/150000 : ℚ) : ℝ))) (hz : (((139261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((211661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (546250649/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((36113/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((46913/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (14885141/125000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36113/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((46913/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1520627633/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18387/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((18387/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(18650863/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((18387/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((18387/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(248738871/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((44087/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72887/50000 : ℚ) : ℝ))) (hy : (((44087/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72887/50000 : ℚ) : ℝ))) (hz : (((44087/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72887/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (469996039/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((105839/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((143239/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (13984739/125000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((105839/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((143239/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (181511773/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59911/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59911/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(393433/80000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59911/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59911/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(146404747/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((125261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((225661/150000 : ℚ) : ℝ))) (hy : (((125261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((225661/150000 : ℚ) : ℝ))) (hz : (((125261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((225661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (3132789/78125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((103339/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145739/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (65567027/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((103339/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145739/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (173445979/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64661/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((64661/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(12769273/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((64661/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((64661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(85544649/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((118261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((232661/150000 : ℚ) : ℝ))) (hy : (((118261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((232661/150000 : ℚ) : ℝ))) (hz : (((118261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((232661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (67921761/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((33613/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((49413/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (122738569/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((33613/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((49413/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (132676321/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23137/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23137/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(81764369/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23137/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23137/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(397312703/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((37087/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79887/50000 : ℚ) : ℝ))) (hy : (((37087/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79887/50000 : ℚ) : ℝ))) (hz : (((37087/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79887/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (285710919/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((98339/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((150739/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (458723991/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((98339/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((150739/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1269408411/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74161/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((74161/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(103426003/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((74161/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((74161/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(114668909/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((104261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((246661/150000 : ℚ) : ℝ))) (hy : (((104261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((246661/150000 : ℚ) : ℝ))) (hz : (((104261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((246661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (47700201/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((95839/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((153239/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (855800597/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((95839/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((153239/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1215251031/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((78911/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((78911/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(517367/40000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((78911/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((78911/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(526709653/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((97261/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((253661/150000 : ℚ) : ℝ))) (hy : (((97261/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((253661/150000 : ℚ) : ℝ))) (hz : (((97261/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((253661/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (183419997/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((31113/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((51913/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (398515947/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31113/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((51913/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1164096021/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27887/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27887/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(160017861/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27887/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27887/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(601810247/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((159/50 : ℚ) : ℝ) ≤ p ∧ p ≤ ((398/125 : ℚ) : ℝ)))
    (hx : (((30087/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86887/50000 : ℚ) : ℝ))) (hy : (((30087/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86887/50000 : ℚ) : ℝ))) (hz : (((30087/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86887/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (138330271/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell20Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell20Weight59⟩

#print axioms solution
