-- Prove2me | solution 1 for Hlawka310.movingContactCell3Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:39:18.758219+00:00
-- url     : https://prove2.me/submissions/ff2a869c-ca53-43e6-9264-8157a304f8cb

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

private def minor310Cell3Weight0Corner0 : MinorBoxPowers := ⟨⟨(5393801702981,5398077826619),(5393801702981,5398077826619)⟩,⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(7882293884454,7889019759431),(7882293884454,7889019759431)⟩,⟨(47842012252618,47860418074637),(47859324426126,47877741165040)⟩⟩
private theorem minor310Cell3Weight0Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (319803411/2000000000 : ℝ)≤minorWeight p (123041/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (123041/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319803411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight0Corner0.range
    (RatInterval.point (123041/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight0Corner1 : MinorBoxPowers := ⟨⟨(5393801702981,5398077826619),(5393801702981,5398077826619)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(8150680942054,8156656897780),(8150680942054,8156656897780)⟩,⟨(50831756647867,50852070147681),(50849650722113,50869975772451)⟩⟩
private theorem minor310Cell3Weight0Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (319803411/2000000000 : ℝ)≤minorWeight p (123041/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (123041/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319803411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight0Corner1.range
    (RatInterval.point (123041/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight0Corner2 : MinorBoxPowers := ⟨⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(8413159946706,8418371928504),(8413159946706,8418371928504)⟩,⟨(51293622180114,51314234305937),(51309285728251,51329907999553)⟩⟩
private theorem minor310Cell3Weight0Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (319803411/2000000000 : ℝ)≤minorWeight p (130441/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130441/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319803411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight0Corner2.range
    (RatInterval.point (130441/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight0Corner3 : MinorBoxPowers := ⟨⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(8699622653669,8703967482984),(8699622653669,8703967482984)⟩,⟨(54367236612213,54389861646425),(54383429659908,54406065414266)⟩⟩
private theorem minor310Cell3Weight0Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (319803411/2000000000 : ℝ)≤minorWeight p (130441/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130441/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319803411/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight0Corner3.range
    (RatInterval.point (130441/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight0 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(123041/150000:ℚ), (130441/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (319803411/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight0Corner0Sound p hp) (minor310Cell3Weight0Corner1Sound p hp) (minor310Cell3Weight0Corner2Sound p hp) (minor310Cell3Weight0Corner3Sound p hp)


private def minor310Cell3Weight1Corner0 : MinorBoxPowers := ⟨⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(9668289953088,9669459008025),(9668289953088,9669459008025)⟩,⟨(48292726812049,48311417350783),(48307863934421,48326564053292)⟩⟩
private theorem minor310Cell3Weight1Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (237488821/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (130441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130441/150000:ℚ))
  have h0 : (((237488821/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight1Corner1 : MinorBoxPowers := ⟨⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(9997489032769,9997498031529),(9997489032769,9997498031529)⟩,⟨(51293622180114,51314234305937),(51309285728251,51329907999553)⟩⟩
private theorem minor310Cell3Weight1Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (237488821/1250000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (130441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130441/150000:ℚ))
  have h0 : (((237488821/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight1Corner2 : MinorBoxPowers := ⟨⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(9539976265631,9540553018052),(9539976265631,9540553018052)⟩,⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(9997489032769,9997498031529),(9997489032769,9997498031529)⟩,⟨(51293622180114,51314234305937),(51309285728251,51329907999553)⟩⟩
private theorem minor310Cell3Weight1Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (237488821/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (130441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130441/150000:ℚ))
  have h0 : (((237488821/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight1Corner3 : MinorBoxPowers := ⟨⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(10474235240482,10474859046379),(10474235240482,10474859046379)⟩,⟨(6470383668358,6474000698869),(6470383668358,6474000698869)⟩,⟨(10336665868012,10337897130241),(10336665868012,10337897130241)⟩,⟨(54367236612213,54389861646425),(54383429659908,54406065414266)⟩⟩
private theorem minor310Cell3Weight1Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (237488821/1250000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (130441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130441/150000:ℚ))
  have h0 : (((237488821/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight1 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(123041/150000:ℚ), (130441/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (237488821/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(123041/150000:ℚ), (130441/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight1Corner0Sound p hp) (minor310Cell3Weight1Corner1Sound p hp) (minor310Cell3Weight1Corner2Sound p hp) (minor310Cell3Weight1Corner3Sound p hp)


private theorem minor310Cell3Weight2First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (29209/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (29209/150000 : ℝ)
  have h2 : (⟨(29209/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29209/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2990164827/2500000000000:ℚ), (15368516431/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17309/150000:ℚ) (11960659308,12064418590)) (right:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(82485743968879/10000000000000:ℚ), (16541952003439/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) (right:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82497704628187/10000000000000:ℚ), (82771234082919/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91737447546543/10000000000000:ℚ), (46186348618269/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1221461083/200000000000:ℚ), (15368516431/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) (right:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(31391549833/1250000000000:ℚ), (6325681363/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(91484420292023/10000000000000:ℚ), (46060782418937/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (91484420292023/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight2Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29209/150000 : ℝ)^p+(197/100 : ℝ)^p) (29209/150000 : ℝ) := by
  let v0 : ℝ := (29209/150000 : ℝ)
  have h0 : (⟨(29209/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29209/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1221461083/200000000000:ℚ), (15368516431/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) (right:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(82485743968879/10000000000000:ℚ), (16541952003439/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) (right:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82546817023029/10000000000000:ℚ), (82771234082919/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11474007566201/1250000000000:ℚ), (46186348618269/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(31391549833/1250000000000:ℚ), (6325681363/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(5721189579693/625000000000:ℚ), (46060782418937/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (5721189579693/625000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight2Data : MinorBoxPowers := ⟨⟨(61073054150,61474065724),(61073054150,61474065724)⟩,⟨(61073054150,61474065724),(61073054150,61474065724)⟩,⟨(82485743968879,82709760017195),(82485743968879,82709760017195)⟩,⟨(259416478123,262834369802),(259416478123,262834369802)⟩,⟨(346234493008058,346536194637243),(347817724304612,348121195805694)⟩⟩

private theorem minor310Cell3Weight2 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(303649/400000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight2First p hp y hy)
  have boundY : minorWeight p (29209/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (29209/150000 : ℝ) (29209/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (29209/150000 : ℝ) y,minorWeight_swap p (29209/150000 : ℝ) (29209/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29209/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (29209/150000:ℚ)) (RatInterval.point_contains (29209/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell3Weight2Data.range (RatInterval.point (29209/150000:ℚ)) (RatInterval.point (29209/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((303649/400000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight3First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17309/150000 : ℝ)^p) (29209/150000 : ℝ) := by
  let v0 : ℝ := (17309/150000 : ℝ)
  have h0 : (⟨(17309/150000:ℚ), (17309/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17309/150000:ℚ)
  let v2 : ℝ := (29209/150000 : ℝ)
  have h2 : (⟨(29209/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29209/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(82485743968879/10000000000000:ℚ), (45407506990393/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) (right:=powerIntervalFromScaled (203/100:ℚ) (90558176730610,90815013980786)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2990164827/2500000000000:ℚ), (1206441859/1000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17309/150000:ℚ) (11960659308,12064418590)) (right:=powerIntervalFromScaled (17309/150000:ℚ) (11960659308,12064418590)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(82497704628187/10000000000000:ℚ), (5676692399961/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(91737447546543/10000000000000:ℚ), (12670377436713/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1221461083/200000000000:ℚ), (15368516431/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) (right:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(31391549833/1250000000000:ℚ), (6325681363/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(91484420292023/10000000000000:ℚ), (78993661793/7812500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (91484420292023/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight3Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29209/150000 : ℝ)^p+(17309/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (29209/150000 : ℝ)
  have h0 : (⟨(29209/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29209/150000:ℚ)
  let v2 : ℝ := (17309/150000 : ℝ)
  have h2 : (⟨(17309/150000:ℚ), (17309/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17309/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1221461083/200000000000:ℚ), (15368516431/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) (right:=powerIntervalFromScaled (29209/150000:ℚ) (61073054150,61474065724)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2990164827/2500000000000:ℚ), (1206441859/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17309/150000:ℚ) (11960659308,12064418590)) (right:=powerIntervalFromScaled (17309/150000:ℚ) (11960659308,12064418590)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(36516856729/5000000000000:ℚ), (36769242157/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(16242697873/2000000000000:ℚ), (16413789699/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(82485743968879/10000000000000:ℚ), (16541952003439/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) (right:=powerIntervalFromScaled (197/100:ℚ) (82485743968879,82709760017195)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(33918137920003/1000000000000:ℚ), (13617334889231/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-34035215874141/1000000000000:ℚ), (-67819862050307/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-67819862050307/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight3Data : MinorBoxPowers := ⟨⟨(61073054150,61474065724),(61073054150,61474065724)⟩,⟨(82485743968879,82709760017195),(82485743968879,82709760017195)⟩,⟨(11960659308,12064418590),(11960659308,12064418590)⟩,⟨(3432599128548,3445779804265),(3432599128548,3445779804265)⟩,⟨(345889018613647,346190334278321),(347469517494600,347772599587845)⟩⟩

private theorem minor310Cell3Weight3 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17309/150000 : ℝ)^p) : minorWeight p x y z≤(49810483/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17309/150000:ℚ), (29209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17309/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight3First p hp y hy)
  have boundY : minorWeight p (29209/150000 : ℝ) y (17309/150000 : ℝ)≤minorWeight p (29209/150000 : ℝ) (197/100 : ℝ) (17309/150000 : ℝ) := by
    rw [minorWeight_swap p (29209/150000 : ℝ) y,minorWeight_swap p (29209/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(29209/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (29209/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (17309/150000:ℚ))
  have exactUpper : ((minor310Cell3Weight3Data.range (RatInterval.point (29209/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (17309/150000:ℚ))).hi:ℝ)≤
      (((49810483/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight4Corner0 : MinorBoxPowers := ⟨⟨(13467817484252,13472972210515),(13467817484252,13472972210515)⟩,⟨(13467817484252,13472972210515),(13467817484252,13472972210515)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(12370938334875,12380409951839),(12370938334875,12380409951839)⟩,⟨(124985866838373,125063459794973),(125098143668854,125175833947853)⟩⟩
private theorem minor310Cell3Weight4Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (111445883/1250000000 : ℝ)≤minorWeight p (165059/150000 : ℝ) (165059/150000 : ℝ) (181459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (165059/150000:ℚ))
    (RatInterval.point_contains (165059/150000:ℚ)) (RatInterval.point_contains (181459/150000:ℚ))
  have h0 : (((111445883/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight4Corner0.range
    (RatInterval.point (165059/150000:ℚ)) (RatInterval.point (165059/150000:ℚ))
    (RatInterval.point (181459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight4Corner1 : MinorBoxPowers := ⟨⟨(13467817484252,13472972210515),(13467817484252,13472972210515)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(13745152026099,13760888897718),(13745152026099,13760888897718)⟩,⟨(147244922471468,147342268165884),(147407847977444,147505341468634)⟩⟩
private theorem minor310Cell3Weight4Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (111445883/1250000000 : ℝ)≤minorWeight p (165059/150000 : ℝ) (181459/150000 : ℝ) (181459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (165059/150000:ℚ))
    (RatInterval.point_contains (181459/150000:ℚ)) (RatInterval.point_contains (181459/150000:ℚ))
  have h0 : (((111445883/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight4Corner1.range
    (RatInterval.point (165059/150000:ℚ)) (RatInterval.point (181459/150000:ℚ))
    (RatInterval.point (181459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight4Corner2 : MinorBoxPowers := ⟨⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(13467817484252,13472972210515),(13467817484252,13472972210515)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(13745152026099,13760888897718),(13745152026099,13760888897718)⟩,⟨(147244922471468,147342268165884),(147407847977444,147505341468634)⟩⟩
private theorem minor310Cell3Weight4Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (111445883/1250000000 : ℝ)≤minorWeight p (181459/150000 : ℝ) (165059/150000 : ℝ) (181459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (181459/150000:ℚ))
    (RatInterval.point_contains (165059/150000:ℚ)) (RatInterval.point_contains (181459/150000:ℚ))
  have h0 : (((111445883/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight4Corner2.range
    (RatInterval.point (181459/150000:ℚ)) (RatInterval.point (165059/150000:ℚ))
    (RatInterval.point (181459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight4Corner3 : MinorBoxPowers := ⟨⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(18085175806107,18098954319740),(18085175806107,18098954319740)⟩,⟨(15272018912904,15295298297226),(15272018912904,15295298297226)⟩,⟨(170955912928524,171075210866712),(171174608301467,171294112663612)⟩⟩
private theorem minor310Cell3Weight4Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (111445883/1250000000 : ℝ)≤minorWeight p (181459/150000 : ℝ) (181459/150000 : ℝ) (181459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (181459/150000:ℚ))
    (RatInterval.point_contains (181459/150000:ℚ)) (RatInterval.point_contains (181459/150000:ℚ))
  have h0 : (((111445883/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight4Corner3.range
    (RatInterval.point (181459/150000:ℚ)) (RatInterval.point (181459/150000:ℚ))
    (RatInterval.point (181459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight4 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(165059/150000:ℚ), (181459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(165059/150000:ℚ), (181459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(165059/150000:ℚ), (181459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (111445883/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(165059/150000:ℚ), (181459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight4Corner0Sound p hp) (minor310Cell3Weight4Corner1Sound p hp) (minor310Cell3Weight4Corner2Sound p hp) (minor310Cell3Weight4Corner3Sound p hp)


private def minor310Cell3Weight5Corner0 : MinorBoxPowers := ⟨⟨(5059593692558,5064020654684),(5059593692558,5064020654684)⟩,⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(7572963018300,7580512617366),(7572963018300,7580512617366)⟩,⟨(46927750071781,46945581571152),(46949177305447,46967022215222)⟩⟩
private theorem minor310Cell3Weight5Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (764195901/5000000000 : ℝ)≤minorWeight p (120541/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120541/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((764195901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight5Corner0.range
    (RatInterval.point (120541/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight5Corner1 : MinorBoxPowers := ⟨⟨(5059593692558,5064020654684),(5059593692558,5064020654684)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(8097573959251,8103700845208),(8097573959251,8103700845208)⟩,⟨(52936194782100,52957877160444),(52959311302682,52981008833433)⟩⟩
private theorem minor310Cell3Weight5Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (764195901/5000000000 : ℝ)≤minorWeight p (120541/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120541/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((764195901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight5Corner1.range
    (RatInterval.point (120541/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight5Corner2 : MinorBoxPowers := ⟨⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(8447394738122,8452504898553),(8447394738122,8452504898553)⟩,⟨(52726050976574,52747595723924),(52744858182314,52766415238824)⟩⟩
private theorem minor310Cell3Weight5Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (764195901/5000000000 : ℝ)≤minorWeight p (132941/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (132941/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((764195901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight5Corner2.range
    (RatInterval.point (132941/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight5Corner3 : MinorBoxPowers := ⟨⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(9032581235328,9035875876469),(9032581235328,9035875876469)⟩,⟨(59014015419878,59039764047028),(59034346740821,59060109237877)⟩⟩
private theorem minor310Cell3Weight5Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (764195901/5000000000 : ℝ)≤minorWeight p (132941/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (132941/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((764195901/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight5Corner3.range
    (RatInterval.point (132941/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight5 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120541/150000:ℚ), (132941/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (764195901/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight5Corner0Sound p hp) (minor310Cell3Weight5Corner1Sound p hp) (minor310Cell3Weight5Corner2Sound p hp) (minor310Cell3Weight5Corner3Sound p hp)


private def minor310Cell3Weight6Corner0 : MinorBoxPowers := ⟨⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(9342745332698,9345022191044),(9342745332698,9345022191044)⟩,⟨(46727608616112,46745314971698),(46744930248108,46762647426187)⟩⟩
private theorem minor310Cell3Weight6Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (14465909/80000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (132941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (132941/150000:ℚ))
  have h0 : (((14465909/80000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (132941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight6Corner1 : MinorBoxPowers := ⟨⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(9989956524434,9989992504539),(9989956524434,9989992504539)⟩,⟨(52726050976574,52747595723924),(52744858182314,52766415238824)⟩⟩
private theorem minor310Cell3Weight6Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (14465909/80000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (132941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (132941/150000:ℚ))
  have h0 : (((14465909/80000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (132941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight6Corner2 : MinorBoxPowers := ⟨⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(9094539718258,9095647835653),(9094539718258,9095647835653)⟩,⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(9989956524434,9989992504539),(9989956524434,9989992504539)⟩,⟨(52726050976574,52747595723924),(52744858182314,52766415238824)⟩⟩
private theorem minor310Cell3Weight6Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (14465909/80000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (132941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (132941/150000:ℚ))
  have h0 : (((14465909/80000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (132941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight6Corner3 : MinorBoxPowers := ⟨⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(10963505612910,10964801961925),(10963505612910,10964801961925)⟩,⟨(6864689492821,6868005385786),(6864689492821,6868005385786)⟩,⟨(10679477073513,10682002752535),(10679477073513,10682002752535)⟩,⟨(59014015419878,59039764047028),(59034346740821,59060109237877)⟩⟩
private theorem minor310Cell3Weight6Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (14465909/80000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (132941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (132941/150000:ℚ))
  have h0 : (((14465909/80000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (132941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight6 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120541/150000:ℚ), (132941/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (14465909/80000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120541/150000:ℚ), (132941/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight6Corner0Sound p hp) (minor310Cell3Weight6Corner1Sound p hp) (minor310Cell3Weight6Corner2Sound p hp) (minor310Cell3Weight6Corner3Sound p hp)


private theorem minor310Cell3Weight7First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (33959/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (33959/150000 : ℝ)
  have h2 : (⟨(33959/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33959/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4401934793/10000000000000:ℚ), (98250694459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12559/150000:ℚ) (4401934793,4445822813)) (right:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(15727836262389/2000000000000:ℚ), (39423955396717/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) (right:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39321791623369/5000000000000:ℚ), (78946161487893/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21862916142593/2500000000000:ℚ), (88103916220489/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2441715679/250000000000:ℚ), (98250694459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) (right:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(401613394881/10000000000000:ℚ), (202199929197/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43523632355989/5000000000000:ℚ), (10962787853201/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43523632355989/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight7Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((33959/150000 : ℝ)^p+(97/50 : ℝ)^p) (33959/150000 : ℝ) := by
  let v0 : ℝ := (33959/150000 : ℝ)
  have h0 : (⟨(33959/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33959/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(2441715679/250000000000:ℚ), (98250694459/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) (right:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(15727836262389/2000000000000:ℚ), (39423955396717/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) (right:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(15747369987821/2000000000000:ℚ), (78946161487893/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21888844283071/2500000000000:ℚ), (88103916220489/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(401613394881/10000000000000:ℚ), (202199929197/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(8715097727389/1000000000000:ℚ), (10962787853201/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (8715097727389/1000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight7Data : MinorBoxPowers := ⟨⟨(97668627160,98250694459),(97668627160,98250694459)⟩,⟨(97668627160,98250694459),(97668627160,98250694459)⟩,⟨(78639181311945,78847910793434),(78639181311945,78847910793434)⟩,⟨(363124566187,367465627617),(363124566187,367465627617)⟩,⟨(320099421861391,320372171142846),(321531357034337,321805679391428)⟩⟩

private theorem minor310Cell3Weight7 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(2295947/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight7First p hp y hy)
  have boundY : minorWeight p (33959/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (33959/150000 : ℝ) (33959/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (33959/150000 : ℝ) y,minorWeight_swap p (33959/150000 : ℝ) (33959/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(33959/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (33959/150000:ℚ)) (RatInterval.point_contains (33959/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell3Weight7Data.range (RatInterval.point (33959/150000:ℚ)) (RatInterval.point (33959/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((2295947/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight8First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(12559/150000 : ℝ)^p) (33959/150000 : ℝ) := by
  let v0 : ℝ := (12559/150000 : ℝ)
  have h0 : (⟨(12559/150000:ℚ), (12559/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12559/150000:ℚ)
  let v2 : ℝ := (33959/150000 : ℝ)
  have h2 : (⟨(33959/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33959/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(15727836262389/2000000000000:ℚ), (47531362429791/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) (right:=powerIntervalFromScaled (103/50:ℚ) (94788312090192,95062724859582)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4401934793/10000000000000:ℚ), (4445822813/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12559/150000:ℚ) (4401934793,4445822813)) (right:=powerIntervalFromScaled (12559/150000:ℚ) (4401934793,4445822813)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(39321791623369/5000000000000:ℚ), (19013434136479/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(21862916142593/2500000000000:ℚ), (106094962481553/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(2441715679/250000000000:ℚ), (98250694459/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) (right:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(401613394881/10000000000000:ℚ), (202199929197/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(43523632355989/5000000000000:ℚ), (6605834317917/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (43523632355989/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight8Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((33959/150000 : ℝ)^p+(12559/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (33959/150000 : ℝ)
  have h0 : (⟨(33959/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (33959/150000:ℚ)
  let v2 : ℝ := (12559/150000 : ℝ)
  have h2 : (⟨(12559/150000:ℚ), (12559/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12559/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2441715679/250000000000:ℚ), (98250694459/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) (right:=powerIntervalFromScaled (33959/150000:ℚ) (97668627160,98250694459)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4401934793/10000000000000:ℚ), (4445822813/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12559/150000:ℚ) (4401934793,4445822813)) (right:=powerIntervalFromScaled (12559/150000:ℚ) (4401934793,4445822813)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(102070561953/10000000000000:ℚ), (12837064659/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(113502464891/10000000000000:ℚ), (28652328319/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(15727836262389/2000000000000:ℚ), (39423955396717/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) (right:=powerIntervalFromScaled (97/50:ℚ) (78639181311945,78847910793434)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(323364313554717/10000000000000:ℚ), (12981520033031/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-81106124590221/2500000000000:ℚ), (-323249704241441/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-323249704241441/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight8Data : MinorBoxPowers := ⟨⟨(97668627160,98250694459),(97668627160,98250694459)⟩,⟨(78639181311945,78847910793434),(78639181311945,78847910793434)⟩,⟨(4401934793,4445822813),(4401934793,4445822813)⟩,⟨(3992220735682,4005381472534),(3992220735682,4005381472534)⟩,⟨(319463967713047,319736019410421),(320891082563048,321164701341900)⟩⟩

private theorem minor310Cell3Weight8 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(12559/150000 : ℝ)^p) : minorWeight p x y z≤(125378193/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12559/150000:ℚ), (33959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(12559/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight8First p hp y hy)
  have boundY : minorWeight p (33959/150000 : ℝ) y (12559/150000 : ℝ)≤minorWeight p (33959/150000 : ℝ) (97/50 : ℝ) (12559/150000 : ℝ) := by
    rw [minorWeight_swap p (33959/150000 : ℝ) y,minorWeight_swap p (33959/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(33959/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (33959/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (12559/150000:ℚ))
  have exactUpper : ((minor310Cell3Weight8Data.range (RatInterval.point (33959/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (12559/150000:ℚ))).hi:ℝ)≤
      (((125378193/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight9Corner0 : MinorBoxPowers := ⟨⟨(11768725828854,11771189661736),(11768725828854,11771189661736)⟩,⟨(11768725828854,11771189661736),(11768725828854,11771189661736)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(11234325613881,11239030014111),(11234325613881,11239030014111)⟩,⟨(119731005337350,119804071478336),(119838709259912,119911867621701)⟩⟩
private theorem minor310Cell3Weight9Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (795623133/10000000000 : ℝ)≤minorWeight p (158059/150000 : ℝ) (158059/150000 : ℝ) (188459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (158059/150000:ℚ))
    (RatInterval.point_contains (158059/150000:ℚ)) (RatInterval.point_contains (188459/150000:ℚ))
  have h0 : (((795623133/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight9Corner0.range
    (RatInterval.point (158059/150000:ℚ)) (RatInterval.point (158059/150000:ℚ))
    (RatInterval.point (188459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight9Corner1 : MinorBoxPowers := ⟨⟨(11768725828854,11771189661736),(11768725828854,11771189661736)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(13661588401762,13676929588289),(13661588401762,13676929588289)⟩,⟨(161569446970041,161679951184575),(161774394982736,161885089798347)⟩⟩
private theorem minor310Cell3Weight9Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (795623133/10000000000 : ℝ)≤minorWeight p (158059/150000 : ℝ) (188459/150000 : ℝ) (188459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (158059/150000:ℚ))
    (RatInterval.point_contains (188459/150000:ℚ)) (RatInterval.point_contains (188459/150000:ℚ))
  have h0 : (((795623133/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight9Corner1.range
    (RatInterval.point (158059/150000:ℚ)) (RatInterval.point (188459/150000:ℚ))
    (RatInterval.point (188459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight9Corner2 : MinorBoxPowers := ⟨⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(11768725828854,11771189661736),(11768725828854,11771189661736)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(13661588401762,13676929588289),(13661588401762,13676929588289)⟩,⟨(161569446970041,161679951184575),(161774394982736,161885089798347)⟩⟩
private theorem minor310Cell3Weight9Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (795623133/10000000000 : ℝ)≤minorWeight p (188459/150000 : ℝ) (158059/150000 : ℝ) (188459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (188459/150000:ℚ))
    (RatInterval.point_contains (158059/150000:ℚ)) (RatInterval.point_contains (188459/150000:ℚ))
  have h0 : (((795623133/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight9Corner2.range
    (RatInterval.point (188459/150000:ℚ)) (RatInterval.point (158059/150000:ℚ))
    (RatInterval.point (188459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight9Corner3 : MinorBoxPowers := ⟨⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(20345995291331,20364579275086),(20345995291331,20364579275086)⟩,⟨(16613280055596,16643642977031),(16613280055596,16643642977031)⟩,⟨(208333047563009,208488558318629),(208652580916704,208808408826845)⟩⟩
private theorem minor310Cell3Weight9Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (795623133/10000000000 : ℝ)≤minorWeight p (188459/150000 : ℝ) (188459/150000 : ℝ) (188459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (188459/150000:ℚ))
    (RatInterval.point_contains (188459/150000:ℚ)) (RatInterval.point_contains (188459/150000:ℚ))
  have h0 : (((795623133/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight9Corner3.range
    (RatInterval.point (188459/150000:ℚ)) (RatInterval.point (188459/150000:ℚ))
    (RatInterval.point (188459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight9 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(158059/150000:ℚ), (188459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(158059/150000:ℚ), (188459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(158059/150000:ℚ), (188459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (795623133/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(158059/150000:ℚ), (188459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight9Corner0Sound p hp) (minor310Cell3Weight9Corner1Sound p hp) (minor310Cell3Weight9Corner2Sound p hp) (minor310Cell3Weight9Corner3Sound p hp)


private def minor310Cell3Weight10Corner0 : MinorBoxPowers := ⟨⟨(4739735328800,4744280130734),(4739735328800,4744280130734)⟩,⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(7270338165626,7278649920460),(7270338165626,7278649920460)⟩,⟨(46157538221174,46174889283327),(46182962036480,46200328907170)⟩⟩
private theorem minor310Cell3Weight10Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (2908623/20000000 : ℝ)≤minorWeight p (39347/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39347/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((2908623/20000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight10Corner0.range
    (RatInterval.point (39347/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight10Corner1 : MinorBoxPowers := ⟨⟨(4739735328800,4744280130734),(4739735328800,4744280130734)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(8039048136288,8045339910658),(8039048136288,8045339910658)⟩,⟨(55225378257598,55248573025280),(55254133003042,55277346918505)⟩⟩
private theorem minor310Cell3Weight10Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (2908623/20000000 : ℝ)≤minorWeight p (39347/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39347/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((2908623/20000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight10Corner1.range
    (RatInterval.point (39347/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight10Corner2 : MinorBoxPowers := ⟨⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(8476158843440,8481183070082),(8476158843440,8481183070082)⟩,⟨(54326131615405,54348729442550),(54348050904426,54370663238821)⟩⟩
private theorem minor310Cell3Weight10Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (2908623/20000000 : ℝ)≤minorWeight p (45147/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (45147/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((2908623/20000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight10Corner2.range
    (RatInterval.point (45147/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight10Corner3 : MinorBoxPowers := ⟨⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(9372363073206,9374540799322),(9372363073206,9374540799322)⟩,⟨(63979135453839,64008321024037),(64004058970902,64033262039001)⟩⟩
private theorem minor310Cell3Weight10Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (2908623/20000000 : ℝ)≤minorWeight p (45147/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (45147/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((2908623/20000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight10Corner3.range
    (RatInterval.point (45147/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight10 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39347/50000:ℚ), (45147/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (2908623/20000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight10Corner0Sound p hp) (minor310Cell3Weight10Corner1Sound p hp) (minor310Cell3Weight10Corner2Sound p hp) (minor310Cell3Weight10Corner3Sound p hp)


private def minor310Cell3Weight11Corner0 : MinorBoxPowers := ⟨⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(9023344227216,9026668601904),(9023344227216,9026668601904)⟩,⟨(45321504624432,45338337770211),(45340565428261,45357410340083)⟩⟩
private theorem minor310Cell3Weight11Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (538219/3125000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (45147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45147/50000:ℚ))
  have h0 : (((538219/3125000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight11Corner1 : MinorBoxPowers := ⟨⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(9977403655836,9977484555075),(9977403655836,9977484555075)⟩,⟨(54326131615405,54348729442550),(54348050904426,54370663238821)⟩⟩
private theorem minor310Cell3Weight11Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (538219/3125000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (45147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45147/50000:ℚ))
  have h0 : (((538219/3125000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight11Corner2 : MinorBoxPowers := ⟨⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(8663442670819,8665038413852),(8663442670819,8665038413852)⟩,⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(9977403655836,9977484555075),(9977403655836,9977484555075)⟩,⟨(54326131615405,54348729442550),(54348050904426,54370663238821)⟩⟩
private theorem minor310Cell3Weight11Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (538219/3125000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (45147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45147/50000:ℚ))
  have h0 : (((538219/3125000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight11Corner3 : MinorBoxPowers := ⟨⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(11468058399675,11470077730292),(11468058399675,11470077730292)⟩,⟨(7275001869727,7277973563200),(7275001869727,7277973563200)⟩,⟨(11028453844614,11032338033971),(11028453844614,11032338033971)⟩,⟨(63979135453839,64008321024037),(64004058970902,64033262039001)⟩⟩
private theorem minor310Cell3Weight11Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (538219/3125000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (45147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45147/50000:ℚ))
  have h0 : (((538219/3125000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight11 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39347/50000:ℚ), (45147/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (538219/3125000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39347/50000:ℚ), (45147/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight11Corner0Sound p hp) (minor310Cell3Weight11Corner1Sound p hp) (minor310Cell3Weight11Corner2Sound p hp) (minor310Cell3Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell3Weight12First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (12903/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (12903/50000 : ℝ)
  have h2 : (⟨(12903/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12903/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1001444703/10000000000000:ℚ), (18458007131/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2603/50000:ℚ) (1001444703,1013353468)) (right:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1872905424699/250000000000:ℚ), (15022076455423/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) (right:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74917218432663/10000000000000:ℚ), (75258046334163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83307946897121/10000000000000:ℚ), (41993989854463/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4589566859/312500000000:ℚ), (18458007131/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) (right:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(301956782787/5000000000000:ℚ), (60778525881/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82700161638311/10000000000000:ℚ), (10423008267919/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82700161638311/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight12Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((12903/50000 : ℝ)^p+(191/100 : ℝ)^p) (12903/50000 : ℝ) := by
  let v0 : ℝ := (12903/50000 : ℝ)
  have h0 : (⟨(12903/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12903/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(4589566859/312500000000:ℚ), (18458007131/1250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) (right:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1872905424699/250000000000:ℚ), (15022076455423/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) (right:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9382885390931/1250000000000:ℚ), (75258046334163/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(41735074218861/5000000000000:ℚ), (41993989854463/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(301956782787/5000000000000:ℚ), (60778525881/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(2589448849341/312500000000:ℚ), (10423008267919/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (2589448849341/312500000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight12Data : MinorBoxPowers := ⟨⟨(146866139488,147664057048),(146866139488,147664057048)⟩,⟨(146866139488,147664057048),(146866139488,147664057048)⟩,⟨(74916216987960,75110382277115),(74916216987960,75110382277115)⟩,⟨(486363064964,491662201102),(486363064964,491662201102)⟩,⟨(295781581173384,296027862271260),(297075089320206,297322766265410)⟩⟩

private theorem minor310Cell3Weight12 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(4155619/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight12First p hp y hy)
  have boundY : minorWeight p (12903/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (12903/50000 : ℝ) (12903/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (12903/50000 : ℝ) y,minorWeight_swap p (12903/50000 : ℝ) (12903/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(12903/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (12903/50000:ℚ)) (RatInterval.point_contains (12903/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell3Weight12Data.range (RatInterval.point (12903/50000:ℚ)) (RatInterval.point (12903/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((4155619/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight13First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2603/50000 : ℝ)^p) (12903/50000 : ℝ) := by
  let v0 : ℝ := (2603/50000 : ℝ)
  have h0 : (⟨(2603/50000:ℚ), (2603/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2603/50000:ℚ)
  let v2 : ℝ := (12903/50000 : ℝ)
  have h2 : (⟨(12903/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12903/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1872905424699/250000000000:ℚ), (99443368624353/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) (right:=powerIntervalFromScaled (209/100:ℚ) (99150576196806,99443368624353)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1001444703/10000000000000:ℚ), (253338367/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2603/50000:ℚ) (1001444703,1013353468)) (right:=powerIntervalFromScaled (2603/50000:ℚ) (1001444703,1013353468)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(74917218432663/10000000000000:ℚ), (99444381977821/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(83307946897121/10000000000000:ℚ), (110979930287249/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(4589566859/312500000000:ℚ), (18458007131/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) (right:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(301956782787/5000000000000:ℚ), (60778525881/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(82700161638311/10000000000000:ℚ), (4415040668867/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (82700161638311/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight13Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((12903/50000 : ℝ)^p+(2603/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (12903/50000 : ℝ)
  have h0 : (⟨(12903/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12903/50000:ℚ)
  let v2 : ℝ := (2603/50000 : ℝ)
  have h2 : (⟨(2603/50000:ℚ), (2603/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2603/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4589566859/312500000000:ℚ), (18458007131/1250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) (right:=powerIntervalFromScaled (12903/50000:ℚ) (146866139488,147664057048)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1001444703/10000000000000:ℚ), (253338367/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2603/50000:ℚ) (1001444703,1013353468)) (right:=powerIntervalFromScaled (2603/50000:ℚ) (1001444703,1013353468)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(147867584191/10000000000000:ℚ), (37169352629/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(8221437681/500000000000:ℚ), (20740498767/1250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1872905424699/250000000000:ℚ), (15022076455423/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) (right:=powerIntervalFromScaled (191/100:ℚ) (74916216987960,75110382277115)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(308055484254491/10000000000000:ℚ), (154577166726303/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-154494952349493/5000000000000:ℚ), (-61577912052871/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-61577912052871/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight13Data : MinorBoxPowers := ⟨⟨(146866139488,147664057048),(146866139488,147664057048)⟩,⟨(74916216987960,75110382277115),(74916216987960,75110382277115)⟩,⟨(1001444703,1013353468),(1001444703,1013353468)⟩,⟨(4540602993882,4553470370144),(4540602993882,4553470370144)⟩,⟨(294819252047180,295064495581214),(296105867977530,296352498888521)⟩⟩

private theorem minor310Cell3Weight13 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2603/50000 : ℝ)^p) : minorWeight p x y z≤(3861239/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2603/50000:ℚ), (12903/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2603/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight13First p hp y hy)
  have boundY : minorWeight p (12903/50000 : ℝ) y (2603/50000 : ℝ)≤minorWeight p (12903/50000 : ℝ) (191/100 : ℝ) (2603/50000 : ℝ) := by
    rw [minorWeight_swap p (12903/50000 : ℝ) y,minorWeight_swap p (12903/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(12903/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (12903/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (2603/50000:ℚ))
  have exactUpper : ((minor310Cell3Weight13Data.range (RatInterval.point (12903/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (2603/50000:ℚ))).hi:ℝ)≤
      (((3861239/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight14Corner0 : MinorBoxPowers := ⟨⟨(10221349483599,10221637124391),(10221349483599,10221637124391)⟩,⟨(10221349483599,10221637124391),(10221349483599,10221637124391)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(10157693172393,10158264879292),(10157693172393,10158264879292)⟩,⟨(116771504973041,116842046458467),(116883609583963,116954246369024)⟩⟩
private theorem minor310Cell3Weight14Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (142591723/2000000000 : ℝ)≤minorWeight p (50353/50000 : ℝ) (50353/50000 : ℝ) (65153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (50353/50000:ℚ))
    (RatInterval.point_contains (50353/50000:ℚ)) (RatInterval.point_contains (65153/50000:ℚ))
  have h0 : (((142591723/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight14Corner0.range
    (RatInterval.point (50353/50000:ℚ)) (RatInterval.point (50353/50000:ℚ))
    (RatInterval.point (65153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight14Corner1 : MinorBoxPowers := ⟨⟨(10221349483599,10221637124391),(10221349483599,10221637124391)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(13528136381500,13542849490087),(13528136381500,13542849490087)⟩,⟨(179225250758525,179352401143637),(179487233948325,179614634666046)⟩⟩
private theorem minor310Cell3Weight14Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (142591723/2000000000 : ℝ)≤minorWeight p (50353/50000 : ℝ) (65153/50000 : ℝ) (65153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (50353/50000:ℚ))
    (RatInterval.point_contains (65153/50000:ℚ)) (RatInterval.point_contains (65153/50000:ℚ))
  have h0 : (((142591723/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight14Corner1.range
    (RatInterval.point (50353/50000:ℚ)) (RatInterval.point (65153/50000:ℚ))
    (RatInterval.point (65153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight14Corner2 : MinorBoxPowers := ⟨⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(10221349483599,10221637124391),(10221349483599,10221637124391)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(13528136381500,13542849490087),(13528136381500,13542849490087)⟩,⟨(179225250758525,179352401143637),(179487233948325,179614634666046)⟩⟩
private theorem minor310Cell3Weight14Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (142591723/2000000000 : ℝ)≤minorWeight p (65153/50000 : ℝ) (50353/50000 : ℝ) (65153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65153/50000:ℚ))
    (RatInterval.point_contains (50353/50000:ℚ)) (RatInterval.point_contains (65153/50000:ℚ))
  have h0 : (((142591723/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight14Corner2.range
    (RatInterval.point (65153/50000:ℚ)) (RatInterval.point (50353/50000:ℚ))
    (RatInterval.point (65153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight14Corner3 : MinorBoxPowers := ⟨⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(22791308236740,22815453853979),(22791308236740,22815453853979)⟩,⟨(18016932668714,18055127966297),(18016932668714,18055127966297)⟩,⟨(252057721916596,252257680651746),(252506145789281,252706570638459)⟩⟩
private theorem minor310Cell3Weight14Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (142591723/2000000000 : ℝ)≤minorWeight p (65153/50000 : ℝ) (65153/50000 : ℝ) (65153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65153/50000:ℚ))
    (RatInterval.point_contains (65153/50000:ℚ)) (RatInterval.point_contains (65153/50000:ℚ))
  have h0 : (((142591723/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight14Corner3.range
    (RatInterval.point (65153/50000:ℚ)) (RatInterval.point (65153/50000:ℚ))
    (RatInterval.point (65153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight14 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(50353/50000:ℚ), (65153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(50353/50000:ℚ), (65153/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(50353/50000:ℚ), (65153/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (142591723/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(50353/50000:ℚ), (65153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight14Corner0Sound p hp) (minor310Cell3Weight14Corner1Sound p hp) (minor310Cell3Weight14Corner2Sound p hp) (minor310Cell3Weight14Corner3Sound p hp)


private def minor310Cell3Weight15Corner0 : MinorBoxPowers := ⟨⟨(4433894884560,4438526462851),(4433894884560,4438526462851)⟩,⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(6974391970489,6983405503162),(6974391970489,6983405503162)⟩,⟨(45527608639437,45544569115553),(45556943169746,45573921787307)⟩⟩
private theorem minor310Cell3Weight15Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (276113487/2000000000 : ℝ)≤minorWeight p (115541/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (115541/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((276113487/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight15Corner0.range
    (RatInterval.point (115541/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight15Corner1 : MinorBoxPowers := ⟨⟨(4433894884560,4438526462851),(4433894884560,4438526462851)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(7975116073482,7981586226799),(7975116073482,7981586226799)⟩,⟨(57707205488172,57732066257228),(57742058919853,57766943274907)⟩⟩
private theorem minor310Cell3Weight15Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (276113487/2000000000 : ℝ)≤minorWeight p (115541/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (115541/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((276113487/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight15Corner1.range
    (RatInterval.point (115541/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight15Corner2 : MinorBoxPowers := ⟨⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(8499446420789,8504400819389),(8499446420789,8504400819389)⟩,⟨(56100359397012,56124138454000),(56125368015954,56149163822616)⟩⟩
private theorem minor310Cell3Weight15Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (276113487/2000000000 : ℝ)≤minorWeight p (137941/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (137941/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((276113487/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight15Corner2.range
    (RatInterval.point (137941/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight15Corner3 : MinorBoxPowers := ⟨⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(9718993720593,9719986676484),(9718993720593,9719986676484)⟩,⟨(69279101325107,69312060105981),(69309102307706,69342082738488)⟩⟩
private theorem minor310Cell3Weight15Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (276113487/2000000000 : ℝ)≤minorWeight p (137941/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (137941/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((276113487/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight15Corner3.range
    (RatInterval.point (137941/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight15 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(115541/150000:ℚ), (137941/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (276113487/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight15Corner0Sound p hp) (minor310Cell3Weight15Corner1Sound p hp) (minor310Cell3Weight15Corner2Sound p hp) (minor310Cell3Weight15Corner3Sound p hp)


private def minor310Cell3Weight16Corner0 : MinorBoxPowers := ⟨⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(8710064463216,8714377040541),(8710064463216,8714377040541)⟩,⟨(44068881384264,44084945659140),(44089261569475,44105338284489)⟩⟩
private theorem minor310Cell3Weight16Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1641660551/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (137941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (137941/150000:ℚ))
  have h0 : (((1641660551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (137941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight16Corner1 : MinorBoxPowers := ⟨⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(9959832397661,9959976079067),(9959832397661,9959976079067)⟩,⟨(56100359397012,56124138454000),(56125368015954,56149163822616)⟩⟩
private theorem minor310Cell3Weight16Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1641660551/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (137941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (137941/150000:ℚ))
  have h0 : (((1641660551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (137941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight16Corner2 : MinorBoxPowers := ⟨⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(8246437880193,8248479139485),(8246437880193,8248479139485)⟩,⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(9959832397661,9959976079067),(9959832397661,9959976079067)⟩,⟨(56100359397012,56124138454000),(56125368015954,56149163822616)⟩⟩
private theorem minor310Cell3Weight16Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1641660551/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (137941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (137941/150000:ℚ))
  have h0 : (((1641660551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (137941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight16Corner3 : MinorBoxPowers := ⟨⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(11988141286861,11990935756125),(11988141286861,11990935756125)⟩,⟨(7701657086750,7704239399575),(7701657086750,7704239399575)⟩,⟨(11383616182093,11388923906185),(11383616182093,11388923906185)⟩,⟨(69279101325107,69312060105981),(69309102307706,69342082738488)⟩⟩
private theorem minor310Cell3Weight16Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1641660551/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (137941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (137941/150000:ℚ))
  have h0 : (((1641660551/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (137941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight16 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(115541/150000:ℚ), (137941/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1641660551/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(115541/150000:ℚ), (137941/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight16Corner0Sound p hp) (minor310Cell3Weight16Corner1Sound p hp) (minor310Cell3Weight16Corner2Sound p hp) (minor310Cell3Weight16Corner3Sound p hp)


private theorem minor310Cell3Weight17First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (43459/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (43459/150000 : ℝ)
  have h2 : (⟨(43459/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43459/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(26998229/5000000000000:ℚ), (826928867/39062500000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3059/150000:ℚ) (53996458,54843776)) (right:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1426294549477/200000000000:ℚ), (71495030917911/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) (right:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17828695367577/2500000000000:ℚ), (71706724707863/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39651018497491/5000000000000:ℚ), (10003088096747/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(105323692479/5000000000000:ℚ), (826928867/39062500000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) (right:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(866182046947/10000000000000:ℚ), (871331639443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78430705355539/10000000000000:ℚ), (79158522727029/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78430705355539/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight17Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((43459/150000 : ℝ)^p+(47/25 : ℝ)^p) (43459/150000 : ℝ) := by
  let v0 : ℝ := (43459/150000 : ℝ)
  have h0 : (⟨(43459/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43459/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(105323692479/5000000000000:ℚ), (826928867/39062500000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) (right:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(1426294549477/200000000000:ℚ), (71495030917911/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) (right:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8940671857351/1250000000000:ℚ), (71706724707863/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39768108421497/5000000000000:ℚ), (10003088096747/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(866182046947/10000000000000:ℚ), (871331639443/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(78664885203551/10000000000000:ℚ), (79158522727029/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (78664885203551/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight17Data : MinorBoxPowers := ⟨⟨(210647384958,211693789952),(210647384958,211693789952)⟩,⟨(210647384958,211693789952),(210647384958,211693789952)⟩,⟨(71314727473850,71495030917911),(71314727473850,71495030917911)⟩,⟨(629735627993,636007675615),(629735627993,636007675615)⟩,⟨(273208831223777,273430983282162),(274375940111739,274599328811816)⟩⟩

private theorem minor310Cell3Weight17 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(11639589/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight17First p hp y hy)
  have boundY : minorWeight p (43459/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (43459/150000 : ℝ) (43459/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (43459/150000 : ℝ) y,minorWeight_swap p (43459/150000 : ℝ) (43459/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(43459/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (43459/150000:ℚ)) (RatInterval.point_contains (43459/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell3Weight17Data.range (RatInterval.point (43459/150000:ℚ)) (RatInterval.point (43459/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((11639589/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight18First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3059/150000 : ℝ)^p) (43459/150000 : ℝ) := by
  let v0 : ℝ := (3059/150000 : ℝ)
  have h0 : (⟨(3059/150000:ℚ), (3059/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3059/150000:ℚ)
  let v2 : ℝ := (43459/150000 : ℝ)
  have h2 : (⟨(43459/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43459/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1426294549477/200000000000:ℚ), (51979553782717/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) (right:=powerIntervalFromScaled (53/25:ℚ) (103647110495590,103959107565434)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(26998229/5000000000000:ℚ), (428467/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3059/150000:ℚ) (53996458,54843776)) (right:=powerIntervalFromScaled (3059/150000:ℚ) (53996458,54843776)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17828695367577/2500000000000:ℚ), (10395916240921/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(39651018497491/5000000000000:ℚ), (116018425248679/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(105323692479/5000000000000:ℚ), (826928867/39062500000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) (right:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(866182046947/10000000000000:ℚ), (871331639443/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(78430705355539/10000000000000:ℚ), (28788060800433/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (78430705355539/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight18Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((43459/150000 : ℝ)^p+(3059/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (43459/150000 : ℝ)
  have h0 : (⟨(43459/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43459/150000:ℚ)
  let v2 : ℝ := (3059/150000 : ℝ)
  have h2 : (⟨(3059/150000:ℚ), (3059/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3059/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(105323692479/5000000000000:ℚ), (826928867/39062500000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) (right:=powerIntervalFromScaled (43459/150000:ℚ) (210647384958,211693789952)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(26998229/5000000000000:ℚ), (428467/78125000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3059/150000:ℚ) (53996458,54843776)) (right:=powerIntervalFromScaled (3059/150000:ℚ) (53996458,54843776)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(26337672677/1250000000000:ℚ), (1654286201/78125000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(117149968067/5000000000000:ℚ), (236311475241/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(1426294549477/200000000000:ℚ), (71495030917911/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) (right:=powerIntervalFromScaled (47/25:ℚ) (71314727473850,71495030917911)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(293246159372471/10000000000000:ℚ), (147136773629061/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-73509811830497/2500000000000:ℚ), (-29300984789723/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-29300984789723/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight18Data : MinorBoxPowers := ⟨⟨(210647384958,211693789952),(210647384958,211693789952)⟩,⟨(71314727473850,71495030917911),(71314727473850,71495030917911)⟩,⟨(53996458,54843776),(53996458,54843776)⟩,⟨(5076206631484,5088557740177),(5076206631484,5088557740177)⟩,⟨(271863798739924,272084527154357),(273021901530741,273243855636542)⟩⟩

private theorem minor310Cell3Weight18 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3059/150000 : ℝ)^p) : minorWeight p x y z≤(93586527/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3059/150000:ℚ), (43459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3059/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight18First p hp y hy)
  have boundY : minorWeight p (43459/150000 : ℝ) y (3059/150000 : ℝ)≤minorWeight p (43459/150000 : ℝ) (47/25 : ℝ) (3059/150000 : ℝ) := by
    rw [minorWeight_swap p (43459/150000 : ℝ) y,minorWeight_swap p (43459/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(43459/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (43459/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (3059/150000:ℚ))
  have exactUpper : ((minor310Cell3Weight18Data.range (RatInterval.point (43459/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (3059/150000:ℚ))).hi:ℝ)≤
      (((93586527/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight19Corner0 : MinorBoxPowers := ⟨⟨(8816810568214,8818235915775),(8816810568214,8818235915775)⟩,⟨(8816810568214,8818235915775),(8816810568214,8818235915775)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(9137480709428,9140435324019),(9137480709428,9140435324019)⟩,⟨(115994369062664,116064250637407),(116145314167435,116215323818388)⟩⟩
private theorem minor310Cell3Weight19Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (320677013/5000000000 : ℝ)≤minorWeight p (144059/150000 : ℝ) (144059/150000 : ℝ) (202459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (144059/150000:ℚ))
    (RatInterval.point_contains (144059/150000:ℚ)) (RatInterval.point_contains (202459/150000:ℚ))
  have h0 : (((320677013/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight19Corner0.range
    (RatInterval.point (144059/150000:ℚ)) (RatInterval.point (144059/150000:ℚ))
    (RatInterval.point (202459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight19Corner1 : MinorBoxPowers := ⟨⟨(8816810568214,8818235915775),(8816810568214,8818235915775)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(13344945397185,13358804094322),(13344945397185,13358804094322)⟩,⟨(200579163173632,200727015173614),(200931773443286,201079972148482)⟩⟩
private theorem minor310Cell3Weight19Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (320677013/5000000000 : ℝ)≤minorWeight p (144059/150000 : ℝ) (202459/150000 : ℝ) (202459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (144059/150000:ℚ))
    (RatInterval.point_contains (202459/150000:ℚ)) (RatInterval.point_contains (202459/150000:ℚ))
  have h0 : (((320677013/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight19Corner1.range
    (RatInterval.point (144059/150000:ℚ)) (RatInterval.point (202459/150000:ℚ))
    (RatInterval.point (202459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight19Corner2 : MinorBoxPowers := ⟨⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(8816810568214,8818235915775),(8816810568214,8818235915775)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(13344945397185,13358804094322),(13344945397185,13358804094322)⟩,⟨(200579163173632,200727015173614),(200931773443286,201079972148482)⟩⟩
private theorem minor310Cell3Weight19Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (320677013/5000000000 : ℝ)≤minorWeight p (202459/150000 : ℝ) (144059/150000 : ℝ) (202459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (202459/150000:ℚ))
    (RatInterval.point_contains (144059/150000:ℚ)) (RatInterval.point_contains (202459/150000:ℚ))
  have h0 : (((320677013/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight19Corner2.range
    (RatInterval.point (202459/150000:ℚ)) (RatInterval.point (144059/150000:ℚ))
    (RatInterval.point (202459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight19Corner3 : MinorBoxPowers := ⟨⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(25428750337437,25459273184304),(25428750337437,25459273184304)⟩,⟨(19483488623996,19530289858372),(19483488623996,19530289858372)⟩,⟨(302921513645349,303175516765105),(303532132979910,303786798435904)⟩⟩
private theorem minor310Cell3Weight19Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (320677013/5000000000 : ℝ)≤minorWeight p (202459/150000 : ℝ) (202459/150000 : ℝ) (202459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (202459/150000:ℚ))
    (RatInterval.point_contains (202459/150000:ℚ)) (RatInterval.point_contains (202459/150000:ℚ))
  have h0 : (((320677013/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight19Corner3.range
    (RatInterval.point (202459/150000:ℚ)) (RatInterval.point (202459/150000:ℚ))
    (RatInterval.point (202459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight19 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(144059/150000:ℚ), (202459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(144059/150000:ℚ), (202459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(144059/150000:ℚ), (202459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (320677013/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(144059/150000:ℚ), (202459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight19Corner0Sound p hp) (minor310Cell3Weight19Corner1Sound p hp) (minor310Cell3Weight19Corner2Sound p hp) (minor310Cell3Weight19Corner3Sound p hp)


private def minor310Cell3Weight20Corner0 : MinorBoxPowers := ⟨⟨(4141741446779,4146430640585),(4141741446779,4146430640585)⟩,⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(6685096709546,6694752844969),(6685096709546,6694752844969)⟩,⟨(45034694823364,45051351162778),(45067885819423,45084562596786)⟩⟩
private theorem minor310Cell3Weight20Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (130764633/1000000000 : ℝ)≤minorWeight p (113041/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (113041/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((130764633/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight20Corner0.range
    (RatInterval.point (113041/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight20Corner1 : MinorBoxPowers := ⟨⟨(4141741446779,4146430640585),(4141741446779,4146430640585)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(7905791686179,7912453193128),(7905791686179,7912453193128)⟩,⟨(60390000491324,60416691663222),(60431460029260,60458179721326)⟩⟩
private theorem minor310Cell3Weight20Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (130764633/1000000000 : ℝ)≤minorWeight p (113041/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (113041/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((130764633/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight20Corner1.range
    (RatInterval.point (113041/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight20Corner2 : MinorBoxPowers := ⟨⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(8517252761227,8522153613476),(8517252761227,8522153613476)⟩,⟨(58055748032850,58080844899882),(58083831267461,58108947180133)⟩⟩
private theorem minor310Cell3Weight20Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (130764633/1000000000 : ℝ)≤minorWeight p (140441/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (140441/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((130764633/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight20Corner2.range
    (RatInterval.point (140441/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight20Corner3 : MinorBoxPowers := ⟨⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(10072237636365,10072498423644),(10072237636365,10072498423644)⟩,⟨(74931003117488,74968095447340),(74966599540807,75003718245136)⟩⟩
private theorem minor310Cell3Weight20Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (130764633/1000000000 : ℝ)≤minorWeight p (140441/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (140441/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((130764633/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight20Corner3.range
    (RatInterval.point (140441/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight20 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(113041/150000:ℚ), (140441/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (130764633/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight20Corner0Sound p hp) (minor310Cell3Weight20Corner1Sound p hp) (minor310Cell3Weight20Corner2Sound p hp) (minor310Cell3Weight20Corner3Sound p hp)


private def minor310Cell3Weight21Corner0 : MinorBoxPowers := ⟨⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(8402883598143,8408126046878),(8402883598143,8408126046878)⟩,⟨(42964687921612,42980081685724),(42985990172743,43001396807002)⟩⟩
private theorem minor310Cell3Weight21Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (313184043/2000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (140441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140441/150000:ℚ))
  have h0 : (((313184043/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight21Corner1 : MinorBoxPowers := ⟨⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(9937245514379,9937469736145),(9937245514379,9937469736145)⟩,⟨(58055748032850,58080844899882),(58083831267461,58108947180133)⟩⟩
private theorem minor310Cell3Weight21Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (313184043/2000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (140441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140441/150000:ℚ))
  have h0 : (((313184043/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight21Corner2 : MinorBoxPowers := ⟨⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(7843278553356,7845724831115),(7843278553356,7845724831115)⟩,⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(9937245514379,9937469736145),(9937245514379,9937469736145)⟩,⟨(58055748032850,58080844899882),(58083831267461,58108947180133)⟩⟩
private theorem minor310Cell3Weight21Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (313184043/2000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (140441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140441/150000:ℚ))
  have h0 : (((313184043/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight21Corner3 : MinorBoxPowers := ⟨⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(12524002359091,12527625859721),(12524002359091,12527625859721)⟩,⟨(8144992152455,8147137754997),(8144992152455,8147137754997)⟩,⟨(11744983865154,11751781071309),(11744983865154,11751781071309)⟩,⟨(74931003117488,74968095447340),(74966599540807,75003718245136)⟩⟩
private theorem minor310Cell3Weight21Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (313184043/2000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (140441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140441/150000:ℚ))
  have h0 : (((313184043/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight21 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(113041/150000:ℚ), (140441/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (313184043/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(113041/150000:ℚ), (140441/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight21Corner0Sound p hp) (minor310Cell3Weight21Corner1Sound p hp) (minor310Cell3Weight21Corner2Sound p hp) (minor310Cell3Weight21Corner3Sound p hp)


private theorem minor310Cell3Weight22First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (48209/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (48209/150000 : ℝ)
  have h2 : (⟨(48209/150000:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48209/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (292347053201/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(67832592979159/10000000000000:ℚ), (67999717067761/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) (right:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67832592979159/10000000000000:ℚ), (34146032060481/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9428730424103/1250000000000:ℚ), (38106971779497/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(291022701627/10000000000000:ℚ), (292347053201/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) (right:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(119668534909/1000000000000:ℚ), (18801569859/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9278317865231/1250000000000:ℚ), (4688578638119/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9278317865231/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight22Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((48209/150000 : ℝ)^p+(37/20 : ℝ)^p) (48209/150000 : ℝ) := by
  let v0 : ℝ := (48209/150000 : ℝ)
  have h0 : (⟨(48209/150000:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48209/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(291022701627/10000000000000:ℚ), (292347053201/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) (right:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(67832592979159/10000000000000:ℚ), (67999717067761/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) (right:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34061807840393/5000000000000:ℚ), (34146032060481/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(37876730318517/5000000000000:ℚ), (38106971779497/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(119668534909/1000000000000:ℚ), (18801569859/156250000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37275080083029/5000000000000:ℚ), (4688578638119/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37275080083029/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight22Data : MinorBoxPowers := ⟨⟨(291022701627,292347053201),(291022701627,292347053201)⟩,⟨(291022701627,292347053201),(291022701627,292347053201)⟩,⟨(67832592979159,67999717067761),(67832592979159,67999717067761)⟩,⟨(793791200602,801032220564),(793791200602,801032220564)⟩,⟨(252309722235716,252509942888373),(253361640683001,253562955319085)⟩⟩

private theorem minor310Cell3Weight22 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(31747973/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight22First p hp y hy)
  have boundY : minorWeight p (48209/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (48209/150000 : ℝ) (48209/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (48209/150000 : ℝ) y,minorWeight_swap p (48209/150000 : ℝ) (48209/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(48209/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (48209/150000:ℚ)) (RatInterval.point_contains (48209/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell3Weight22Data.range (RatInterval.point (48209/150000:ℚ)) (RatInterval.point (48209/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((31747973/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight23First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (48209/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (48209/150000 : ℝ)
  have h2 : (⟨(48209/150000:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48209/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(67832592979159/10000000000000:ℚ), (27153026894189/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) (right:=powerIntervalFromScaled (43/20:ℚ) (108280059877371,108612107576756)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(67832592979159/10000000000000:ℚ), (54306053788379/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(9428730424103/1250000000000:ℚ), (60605556027831/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(291022701627/10000000000000:ℚ), (292347053201/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) (right:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(119668534909/1000000000000:ℚ), (18801569859/156250000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9278317865231/1250000000000:ℚ), (30003606676643/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9278317865231/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight23Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((48209/150000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (48209/150000 : ℝ)
  have h0 : (⟨(48209/150000:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48209/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(291022701627/10000000000000:ℚ), (292347053201/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) (right:=powerIntervalFromScaled (48209/150000:ℚ) (291022701627,292347053201)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(291022701627/10000000000000:ℚ), (292347053203/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(323617244209/10000000000000:ℚ), (2610074491/80000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(67832592979159/10000000000000:ℚ), (67999717067761/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) (right:=powerIntervalFromScaled (37/20:ℚ) (67832592979159,67999717067761)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(278927622330301/10000000000000:ℚ), (55977367090181/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-34945402275837/1250000000000:ℚ), (-139300681509463/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-139300681509463/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight23Data : MinorBoxPowers := ⟨⟨(291022701627,292347053201),(291022701627,292347053201)⟩,⟨(67832592979159,67999717067761),(67832592979159,67999717067761)⟩,⟨(0,2),(0,2)⟩,⟨(5597792411554,5609445781706),(5597792411554,5609445781706)⟩,⟨(250510653421338,250709005565308),(251551347860101,251750780480862)⟩⟩

private theorem minor310Cell3Weight23 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(223920449/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (48209/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight23First p hp y hy)
  have boundY : minorWeight p (48209/150000 : ℝ) y (0 : ℝ)≤minorWeight p (48209/150000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (48209/150000 : ℝ) y,minorWeight_swap p (48209/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(48209/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (48209/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight23Data.range (RatInterval.point (48209/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((223920449/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell3Weight24Corner0 : MinorBoxPowers := ⟨⟨(7549246218032,7551971196567),(7549246218032,7551971196567)⟩,⟨(7549246218032,7551971196567),(7549246218032,7551971196567)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(8176020676439,8181924180230),(8176020676439,8181924180230)⟩,⟨(117363667225722,117434712404429),(117560120431237,117631332875572)⟩⟩
private theorem minor310Cell3Weight24Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (578394361/10000000000 : ℝ)≤minorWeight p (137059/150000 : ℝ) (137059/150000 : ℝ) (209459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (137059/150000:ℚ))
    (RatInterval.point_contains (137059/150000:ℚ)) (RatInterval.point_contains (209459/150000:ℚ))
  have h0 : (((578394361/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight24Corner0.range
    (RatInterval.point (137059/150000:ℚ)) (RatInterval.point (137059/150000:ℚ))
    (RatInterval.point (209459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight24Corner1 : MinorBoxPowers := ⟨⟨(7549246218032,7551971196567),(7549246218032,7551971196567)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(13112224064837,13125010460925),(13112224064837,13125010460925)⟩,⟨(226062910523970,226236196328358),(226526657543223,226700412988454)⟩⟩
private theorem minor310Cell3Weight24Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (578394361/10000000000 : ℝ)≤minorWeight p (137059/150000 : ℝ) (209459/150000 : ℝ) (209459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (137059/150000:ℚ))
    (RatInterval.point_contains (209459/150000:ℚ)) (RatInterval.point_contains (209459/150000:ℚ))
  have h0 : (((578394361/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight24Corner1.range
    (RatInterval.point (137059/150000:ℚ)) (RatInterval.point (209459/150000:ℚ))
    (RatInterval.point (209459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight24Corner2 : MinorBoxPowers := ⟨⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(7549246218032,7551971196567),(7549246218032,7551971196567)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(13112224064837,13125010460925),(13112224064837,13125010460925)⟩,⟨(226062910523970,226236196328358),(226526657543223,226700412988454)⟩⟩
private theorem minor310Cell3Weight24Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (578394361/10000000000 : ℝ)≤minorWeight p (209459/150000 : ℝ) (137059/150000 : ℝ) (209459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209459/150000:ℚ))
    (RatInterval.point_contains (137059/150000:ℚ)) (RatInterval.point_contains (209459/150000:ℚ))
  have h0 : (((578394361/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight24Corner2.range
    (RatInterval.point (209459/150000:ℚ)) (RatInterval.point (137059/150000:ℚ))
    (RatInterval.point (209459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight24Corner3 : MinorBoxPowers := ⟨⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(28265987989403,28303764441040),(28265987989403,28303764441040)⟩,⟨(21013445754238,21069650679305),(21013445754238,21069650679305)⟩,⟨(361781607654175,362100765065432),(362593622440779,362913696134273)⟩⟩
private theorem minor310Cell3Weight24Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (578394361/10000000000 : ℝ)≤minorWeight p (209459/150000 : ℝ) (209459/150000 : ℝ) (209459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209459/150000:ℚ))
    (RatInterval.point_contains (209459/150000:ℚ)) (RatInterval.point_contains (209459/150000:ℚ))
  have h0 : (((578394361/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight24Corner3.range
    (RatInterval.point (209459/150000:ℚ)) (RatInterval.point (209459/150000:ℚ))
    (RatInterval.point (209459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight24 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(137059/150000:ℚ), (209459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(137059/150000:ℚ), (209459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(137059/150000:ℚ), (209459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (578394361/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(137059/150000:ℚ), (209459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight24Corner0Sound p hp) (minor310Cell3Weight24Corner1Sound p hp) (minor310Cell3Weight24Corner2Sound p hp) (minor310Cell3Weight24Corner3Sound p hp)


private def minor310Cell3Weight25Corner0 : MinorBoxPowers := ⟨⟨(3862944932042,3867664449952),(3862944932042,3867664449952)⟩,⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(6402424280874,6412665059581),(6402424280874,6412665059581)⟩,⟨(44676025819076,44692461686255),(44713049806714,44729508399699)⟩⟩
private theorem minor310Cell3Weight25Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1235970283/10000000000 : ℝ)≤minorWeight p (36847/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36847/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1235970283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight25Corner0.range
    (RatInterval.point (36847/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight25Corner1 : MinorBoxPowers := ⟨⟨(3862944932042,3867664449952),(3862944932042,3867664449952)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(7831090245387,7837955515288),(7831090245387,7837955515288)⟩,⟨(63282504736401,63311202196688),(63331127154663,63359858622359)⟩⟩
private theorem minor310Cell3Weight25Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1235970283/10000000000 : ℝ)≤minorWeight p (36847/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36847/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1235970283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight25Corner1.range
    (RatInterval.point (36847/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight25Corner2 : MinorBoxPowers := ⟨⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(8529574276558,8534437998261),(8529574276558,8534437998261)⟩,⟨(60199828716833,60226389158626),(60230979146483,60257560991965)⟩⟩
private theorem minor310Cell3Weight25Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1235970283/10000000000 : ℝ)≤minorWeight p (47647/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47647/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1235970283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight25Corner2.range
    (RatInterval.point (47647/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight25Corner3 : MinorBoxPowers := ⟨⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(10431317518822,10432902129592),(10431317518822,10432902129592)⟩,⟨(80952527734763,80994139209988),(80994271670584,81035914868844)⟩⟩
private theorem minor310Cell3Weight25Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1235970283/10000000000 : ℝ)≤minorWeight p (47647/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47647/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((1235970283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight25Corner3.range
    (RatInterval.point (47647/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight25 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36847/50000:ℚ), (47647/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1235970283/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight25Corner0Sound p hp) (minor310Cell3Weight25Corner1Sound p hp) (minor310Cell3Weight25Corner2Sound p hp) (minor310Cell3Weight25Corner3Sound p hp)


private def minor310Cell3Weight26Corner0 : MinorBoxPowers := ⟨⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(8101778912672,8107893893410),(8101778912672,8107893893410)⟩,⟨(42004361609351,42019177891918),(42026207993816,42041037353919)⟩⟩
private theorem minor310Cell3Weight26Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1494717061/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (47647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47647/50000:ℚ))
  have h0 : (((1494717061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight26Corner1 : MinorBoxPowers := ⟨⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(9909646569791,9909968954995),(9909646569791,9909968954995)⟩,⟨(60199828716833,60226389158626),(60230979146483,60257560991965)⟩⟩
private theorem minor310Cell3Weight26Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1494717061/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (47647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47647/50000:ℚ))
  have h0 : (((1494717061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight26Corner2 : MinorBoxPowers := ⟨⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(7453718353728,7456530745144),(7453718353728,7456530745144)⟩,⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(9909646569791,9909968954995),(9909646569791,9909968954995)⟩,⟨(60199828716833,60226389158626),(60230979146483,60257560991965)⟩⟩
private theorem minor310Cell3Weight26Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1494717061/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (47647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47647/50000:ℚ))
  have h0 : (((1494717061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight26Corner3 : MinorBoxPowers := ⟨⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(13075890094513,13080398271818),(13075890094513,13080398271818)⟩,⟨(8605344784732,8607004170023),(8605344784732,8607004170023)⟩,⟨(12112576456971,12120930007679),(12112576456971,12120930007679)⟩,⟨(80952527734763,80994139209988),(80994271670584,81035914868844)⟩⟩
private theorem minor310Cell3Weight26Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1494717061/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (47647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47647/50000:ℚ))
  have h0 : (((1494717061/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight26 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36847/50000:ℚ), (47647/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1494717061/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36847/50000:ℚ), (47647/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight26Corner0Sound p hp) (minor310Cell3Weight26Corner1Sound p hp) (minor310Cell3Weight26Corner2Sound p hp) (minor310Cell3Weight26Corner3Sound p hp)


private theorem minor310Cell3Weight27First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (17653/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (17653/50000 : ℝ)
  have h2 : (⟨(17653/50000:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17653/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (391655819979/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(32233848749453/5000000000000:ℚ), (2019447032371/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) (right:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32233848749453/5000000000000:ℚ), (65013960855851/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71688079618783/10000000000000:ℚ), (7255558031513/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(390028172927/10000000000000:ℚ), (391655819979/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) (right:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64151833883/400000000000:ℚ), (806027677517/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(70076024263749/10000000000000:ℚ), (14190356893611/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (70076024263749/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight27Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17653/50000 : ℝ)^p+(91/50 : ℝ)^p) (17653/50000 : ℝ) := by
  let v0 : ℝ := (17653/50000 : ℝ)
  have h0 : (⟨(17653/50000:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17653/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(390028172927/10000000000000:ℚ), (391655819979/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) (right:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(32233848749453/5000000000000:ℚ), (2019447032371/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) (right:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(64857725671833/10000000000000:ℚ), (65013960855851/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(36060895473539/5000000000000:ℚ), (7255558031513/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(64151833883/400000000000:ℚ), (806027677517/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(17627433898011/2500000000000:ℚ), (14190356893611/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (17627433898011/2500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight27Data : MinorBoxPowers := ⟨⟨(390028172927,391655819979),(390028172927,391655819979)⟩,⟨(390028172927,391655819979),(390028172927,391655819979)⟩,⟨(64467697498906,64622305035872),(64467697498906,64622305035872)⟩,⟨(979034260081,987222628724),(979034260081,987222628724)⟩,⟨(233013600667857,233193949766166),(233960743519313,234142059087307)⟩⟩

private theorem minor310Cell3Weight27 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(42367597/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight27First p hp y hy)
  have boundY : minorWeight p (17653/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (17653/50000 : ℝ) (17653/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (17653/50000 : ℝ) y,minorWeight_swap p (17653/50000 : ℝ) (17653/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17653/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (17653/50000:ℚ)) (RatInterval.point_contains (17653/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell3Weight27Data.range (RatInterval.point (17653/50000:ℚ)) (RatInterval.point (17653/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((42367597/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight28First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (17653/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (17653/50000 : ℝ)
  have h2 : (⟨(17653/50000:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17653/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(32233848749453/5000000000000:ℚ), (113404538110719/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) (right:=powerIntervalFromScaled (109/50:ℚ) (113051572635330,113404538110719)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(32233848749453/5000000000000:ℚ), (113404538110721/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(71688079618783/10000000000000:ℚ), (25311892906313/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(390028172927/10000000000000:ℚ), (391655819979/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) (right:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(64151833883/400000000000:ℚ), (806027677517/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(70076024263749/10000000000000:ℚ), (12495566868449/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (70076024263749/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight28Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17653/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (17653/50000 : ℝ)
  have h0 : (⟨(17653/50000:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17653/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(390028172927/10000000000000:ℚ), (391655819979/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) (right:=powerIntervalFromScaled (17653/50000:ℚ) (390028172927,391655819979)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(390028172927/10000000000000:ℚ), (391655819981/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(216855664147/5000000000000:ℚ), (437087895099/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(32233848749453/5000000000000:ℚ), (2019447032371/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) (right:=powerIntervalFromScaled (91/50:ℚ) (64467697498906,64622305035872)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(265091172115501/10000000000000:ℚ), (5319708150553/200000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-66387924049839/2500000000000:ℚ), (-132327042110201/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-132327042110201/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight28Data : MinorBoxPowers := ⟨⟨(390028172927,391655819979),(390028172927,391655819979)⟩,⟨(64467697498906,64622305035872),(64467697498906,64622305035872)⟩,⟨(0,2),(0,2)⟩,⟨(6104338578044,6115147462464),(6104338578044,6115147462464)⟩,⟨(230680180873969,230858152986645),(231613748434425,231792670851226)⟩⟩

private theorem minor310Cell3Weight28 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(132546009/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17653/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight28First p hp y hy)
  have boundY : minorWeight p (17653/50000 : ℝ) y (0 : ℝ)≤minorWeight p (17653/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (17653/50000 : ℝ) y,minorWeight_swap p (17653/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(17653/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (17653/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight28Data.range (RatInterval.point (17653/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((132546009/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight29Corner0 : MinorBoxPowers := ⟨⟨(6411522280602,6415181664758),(6411522280602,6415181664758)⟩,⟨(6411522280602,6415181664758),(6411522280602,6415181664758)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(7273202945938,7281507694122),(7273202945938,7281507694122)⟩,⟨(120879676086484,120953726993348),(121124778401493,121199039785197)⟩⟩
private theorem minor310Cell3Weight29Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (249664283/5000000000 : ℝ)≤minorWeight p (43353/50000 : ℝ) (43353/50000 : ℝ) (72153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (43353/50000:ℚ))
    (RatInterval.point_contains (43353/50000:ℚ)) (RatInterval.point_contains (72153/50000:ℚ))
  have h0 : (((249664283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight29Corner0.range
    (RatInterval.point (43353/50000:ℚ)) (RatInterval.point (43353/50000:ℚ))
    (RatInterval.point (72153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight29Corner1 : MinorBoxPowers := ⟨⟨(6411522280602,6415181664758),(6411522280602,6415181664758)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(12830243436757,12841750586848),(12830243436757,12841750586848)⟩,⟨(256149352555991,256353571565576),(256745077807698,256949918443350)⟩⟩
private theorem minor310Cell3Weight29Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (249664283/5000000000 : ℝ)≤minorWeight p (43353/50000 : ℝ) (72153/50000 : ℝ) (72153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (43353/50000:ℚ))
    (RatInterval.point_contains (72153/50000:ℚ)) (RatInterval.point_contains (72153/50000:ℚ))
  have h0 : (((249664283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight29Corner1.range
    (RatInterval.point (43353/50000:ℚ)) (RatInterval.point (72153/50000:ℚ))
    (RatInterval.point (72153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight29Corner2 : MinorBoxPowers := ⟨⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(6411522280602,6415181664758),(6411522280602,6415181664758)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(12830243436757,12841750586848),(12830243436757,12841750586848)⟩,⟨(256149352555991,256353571565576),(256745077807698,256949918443350)⟩⟩
private theorem minor310Cell3Weight29Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (249664283/5000000000 : ℝ)≤minorWeight p (72153/50000 : ℝ) (43353/50000 : ℝ) (72153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72153/50000:ℚ))
    (RatInterval.point_contains (43353/50000:ℚ)) (RatInterval.point_contains (72153/50000:ℚ))
  have h0 : (((249664283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight29Corner2.range
    (RatInterval.point (72153/50000:ℚ)) (RatInterval.point (43353/50000:ℚ))
    (RatInterval.point (72153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight29Corner3 : MinorBoxPowers := ⟨⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(31310717344328,31356685864020),(31310717344328,31356685864020)⟩,⟨(22607288704698,22673718767444),(22607288704698,22673718767444)⟩,⟨(429563683166383,429960780336121),(430622875698338,431021212844313)⟩⟩
private theorem minor310Cell3Weight29Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (249664283/5000000000 : ℝ)≤minorWeight p (72153/50000 : ℝ) (72153/50000 : ℝ) (72153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72153/50000:ℚ))
    (RatInterval.point_contains (72153/50000:ℚ)) (RatInterval.point_contains (72153/50000:ℚ))
  have h0 : (((249664283/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight29Corner3.range
    (RatInterval.point (72153/50000:ℚ)) (RatInterval.point (72153/50000:ℚ))
    (RatInterval.point (72153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight29 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(43353/50000:ℚ), (72153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(43353/50000:ℚ), (72153/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(43353/50000:ℚ), (72153/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (249664283/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(43353/50000:ℚ), (72153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight29Corner0Sound p hp) (minor310Cell3Weight29Corner1Sound p hp) (minor310Cell3Weight29Corner2Sound p hp) (minor310Cell3Weight29Corner3Sound p hp)


private def minor310Cell3Weight30Corner0 : MinorBoxPowers := ⟨⟨(3597176102788,3601900489062),(3597176102788,3601900489062)⟩,⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(6126346192259,6137114883545),(6126346192259,6137114883545)⟩,⟨(44449319041898,44465615918268),(44490182630805,44506504539117)⟩⟩
private theorem minor310Cell3Weight30Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165897879/10000000000 : ℝ)≤minorWeight p (108041/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (108041/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1165897879/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight30Corner0.range
    (RatInterval.point (108041/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight30Corner1 : MinorBoxPowers := ⟨⟨(3597176102788,3601900489062),(3597176102788,3601900489062)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(7751028423347,7758109249145),(7751028423347,7758109249145)⟩,⟨(66393869120220,66424760939377),(66450263057788,66481194986040)⟩⟩
private theorem minor310Cell3Weight30Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165897879/10000000000 : ℝ)≤minorWeight p (108041/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (108041/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1165897879/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight30Corner1.range
    (RatInterval.point (108041/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight30Corner2 : MinorBoxPowers := ⟨⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(8536408490097,8541251589658),(8536408490097,8541251589658)⟩,⟨(62540648616254,62568828352340),(62574865406086,62603068973871)⟩⟩
private theorem minor310Cell3Weight30Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165897879/10000000000 : ℝ)≤minorWeight p (145441/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145441/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1165897879/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight30Corner2.range
    (RatInterval.point (145441/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight30Corner3 : MinorBoxPowers := ⟨⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(10797249882783,10800229494648),(10797249882783,10800229494648)⟩,⟨(87361970288278,87408512985394),(87410449327744,87457029774846)⟩⟩
private theorem minor310Cell3Weight30Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1165897879/10000000000 : ℝ)≤minorWeight p (145441/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145441/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((1165897879/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight30Corner3.range
    (RatInterval.point (145441/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight30 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(108041/150000:ℚ), (145441/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1165897879/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight30Corner0Sound p hp) (minor310Cell3Weight30Corner1Sound p hp) (minor310Cell3Weight30Corner2Sound p hp) (minor310Cell3Weight30Corner3Sound p hp)


private def minor310Cell3Weight31Corner0 : MinorBoxPowers := ⟨⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(7806727402721,7813658577451),(7806727402721,7813658577451)⟩,⟨(41183833217039,41198160356346),(41205862078084,41220202297348)⟩⟩
private theorem minor310Cell3Weight31Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (7138599/50000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (145441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145441/150000:ℚ))
  have h0 : (((7138599/50000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight31Corner1 : MinorBoxPowers := ⟨⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(9877039934222,9877477940314),(9877039934222,9877477940314)⟩,⟨(62540648616254,62568828352340),(62574865406086,62603068973871)⟩⟩
private theorem minor310Cell3Weight31Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (7138599/50000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (145441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145441/150000:ℚ))
  have h0 : (((7138599/50000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight31Corner2 : MinorBoxPowers := ⟨⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(7077511407708,7080652582116),(7077511407708,7080652582116)⟩,⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(9877039934222,9877477940314),(9877039934222,9877477940314)⟩,⟨(62540648616254,62568828352340),(62574865406086,62603068973871)⟩⟩
private theorem minor310Cell3Weight31Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (7138599/50000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (145441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145441/150000:ℚ))
  have h0 : (((7138599/50000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight31Corner3 : MinorBoxPowers := ⟨⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(13644053359923,13649503628534),(13644053359923,13649503628534)⟩,⟨(9083053399622,9084174854921),(9083053399622,9084174854921)⟩,⟨(12486413310010,12496390975332),(12486413310010,12496390975332)⟩,⟨(87361970288278,87408512985394),(87410449327744,87457029774846)⟩⟩
private theorem minor310Cell3Weight31Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (7138599/50000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (145441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145441/150000:ℚ))
  have h0 : (((7138599/50000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight31 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(108041/150000:ℚ), (145441/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (7138599/50000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(108041/150000:ℚ), (145441/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight31Corner0Sound p hp) (minor310Cell3Weight31Corner1Sound p hp) (minor310Cell3Weight31Corner2Sound p hp) (minor310Cell3Weight31Corner3Sound p hp)


private theorem minor310Cell3Weight32First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (57709/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (57709/150000 : ℝ)
  have h2 : (⟨(57709/150000:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57709/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (15989833713/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(61217928868049/10000000000000:ℚ), (306803315727/50000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) (right:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61217928868049/10000000000000:ℚ), (7734042228027/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6807433690127/1000000000000:ℚ), (34524764505913/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(127430839281/2500000000000:ℚ), (15989833713/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) (right:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2095982444493/10000000000000:ℚ), (2106052978007/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65968283923263/10000000000000:ℚ), (66953546567333/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65968283923263/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight32Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((57709/150000 : ℝ)^p+(179/100 : ℝ)^p) (57709/150000 : ℝ) := by
  let v0 : ℝ := (57709/150000 : ℝ)
  have h0 : (⟨(57709/150000:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57709/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(127430839281/2500000000000:ℚ), (15989833713/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) (right:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(61217928868049/10000000000000:ℚ), (306803315727/50000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) (right:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61727652225173/10000000000000:ℚ), (7734042228027/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(8580143659299/1250000000000:ℚ), (34524764505913/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2095982444493/10000000000000:ℚ), (2106052978007/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(13307019259277/2000000000000:ℚ), (66953546567333/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (13307019259277/2000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight32Data : MinorBoxPowers := ⟨⟨(509723357124,511674678816),(509723357124,511674678816)⟩,⟨(509723357124,511674678816),(509723357124,511674678816)⟩,⟨(61217928868049,61360663145400),(61217928868049,61360663145400)⟩,⟨(1185932335542,1195029681937),(1185932335542,1195029681937)⟩,⟨(215250752666920,215413156266063),(216102767803482,216266024174248)⟩⟩

private theorem minor310Cell3Weight32 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(27759013/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight32First p hp y hy)
  have boundY : minorWeight p (57709/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (57709/150000 : ℝ) (57709/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (57709/150000 : ℝ) y,minorWeight_swap p (57709/150000 : ℝ) (57709/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(57709/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (57709/150000:ℚ)) (RatInterval.point_contains (57709/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell3Weight32Data.range (RatInterval.point (57709/150000:ℚ)) (RatInterval.point (57709/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((27759013/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight33First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (57709/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (57709/150000 : ℝ)
  have h2 : (⟨(57709/150000:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57709/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(61217928868049/10000000000000:ℚ), (118338572134261/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) (right:=powerIntervalFromScaled (221/100:ℚ) (117963800422806,118338572134261)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(61217928868049/10000000000000:ℚ), (118338572134263/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(6807433690127/1000000000000:ℚ), (66032923250919/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(127430839281/2500000000000:ℚ), (15989833713/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) (right:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2095982444493/10000000000000:ℚ), (2106052978007/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(65968283923263/10000000000000:ℚ), (25993972811469/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (65968283923263/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight33Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((57709/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (57709/150000 : ℝ)
  have h0 : (⟨(57709/150000:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (57709/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(127430839281/2500000000000:ℚ), (15989833713/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) (right:=powerIntervalFromScaled (57709/150000:ℚ) (509723357124,511674678816)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(127430839281/2500000000000:ℚ), (255837339409/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(566812373121/10000000000000:ℚ), (571028941561/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(61217928868049/10000000000000:ℚ), (306803315727/50000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) (right:=powerIntervalFromScaled (179/100:ℚ) (61217928868049,61360663145400)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(251728123505417/10000000000000:ℚ), (252560489506467/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-125996838566673/5000000000000:ℚ), (-15697318410241/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-15697318410241/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight33Data : MinorBoxPowers := ⟨⟨(509723357124,511674678816),(509723357124,511674678816)⟩,⟨(61217928868049,61360663145400),(61217928868049,61360663145400)⟩,⟨(0,2),(0,2)⟩,⟨(6594986910430,6604834147602),(6594986910430,6604834147602)⟩,⟨(212299666977050,212459123303961),(213135661903780,213295952127028)⟩⟩

private theorem minor310Cell3Weight33 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(311109021/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (57709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight33First p hp y hy)
  have boundY : minorWeight p (57709/150000 : ℝ) y (0 : ℝ)≤minorWeight p (57709/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (57709/150000 : ℝ) y,minorWeight_swap p (57709/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(57709/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (57709/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight33Data.range (RatInterval.point (57709/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((311109021/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight34Corner0 : MinorBoxPowers := ⟨⟨(5396260837554,5400535750750),(5396260837554,5400535750750)⟩,⟨(5396260837554,5400535750750),(5396260837554,5400535750750)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(6428318369608,6438507420458),(6428318369608,6438507420458)⟩,⟨(126585538053244,126664519947247),(126884127122068,126963368822818)⟩⟩
private theorem minor310Cell3Weight34Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (427545743/10000000000 : ℝ)≤minorWeight p (123059/150000 : ℝ) (123059/150000 : ℝ) (223459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (123059/150000:ℚ))
    (RatInterval.point_contains (123059/150000:ℚ)) (RatInterval.point_contains (223459/150000:ℚ))
  have h0 : (((427545743/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight34Corner0.range
    (RatInterval.point (123059/150000:ℚ)) (RatInterval.point (123059/150000:ℚ))
    (RatInterval.point (223459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight34Corner1 : MinorBoxPowers := ⟨⟨(5396260837554,5400535750750),(5396260837554,5400535750750)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(12499341404088,12509375965283),(12499341404088,12509375965283)⟩,⟨(291356292845199,291597809098077),(292108647761701,292350972938714)⟩⟩
private theorem minor310Cell3Weight34Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (427545743/10000000000 : ℝ)≤minorWeight p (123059/150000 : ℝ) (223459/150000 : ℝ) (223459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (123059/150000:ℚ))
    (RatInterval.point_contains (223459/150000:ℚ)) (RatInterval.point_contains (223459/150000:ℚ))
  have h0 : (((427545743/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight34Corner1.range
    (RatInterval.point (123059/150000:ℚ)) (RatInterval.point (223459/150000:ℚ))
    (RatInterval.point (223459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight34Corner2 : MinorBoxPowers := ⟨⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(5396260837554,5400535750750),(5396260837554,5400535750750)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(12499341404088,12509375965283),(12499341404088,12509375965283)⟩,⟨(291356292845199,291597809098077),(292108647761701,292350972938714)⟩⟩
private theorem minor310Cell3Weight34Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (427545743/10000000000 : ℝ)≤minorWeight p (223459/150000 : ℝ) (123059/150000 : ℝ) (223459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (223459/150000:ℚ))
    (RatInterval.point_contains (123059/150000:ℚ)) (RatInterval.point_contains (223459/150000:ℚ))
  have h0 : (((427545743/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight34Corner2.range
    (RatInterval.point (223459/150000:ℚ)) (RatInterval.point (123059/150000:ℚ))
    (RatInterval.point (223459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight34Corner3 : MinorBoxPowers := ⟨⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(34570663424263,34625825837731),(34570663424263,34625825837731)⟩,⟨(24265489706451,24342989572602),(24265489706451,24342989572602)⟩,⟨(507264823250839,507754493269662),(508624291026955,509115608192742)⟩⟩
private theorem minor310Cell3Weight34Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (427545743/10000000000 : ℝ)≤minorWeight p (223459/150000 : ℝ) (223459/150000 : ℝ) (223459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (223459/150000:ℚ))
    (RatInterval.point_contains (223459/150000:ℚ)) (RatInterval.point_contains (223459/150000:ℚ))
  have h0 : (((427545743/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight34Corner3.range
    (RatInterval.point (223459/150000:ℚ)) (RatInterval.point (223459/150000:ℚ))
    (RatInterval.point (223459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight34 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(123059/150000:ℚ), (223459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(123059/150000:ℚ), (223459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(123059/150000:ℚ), (223459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (427545743/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(123059/150000:ℚ), (223459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight34Corner0Sound p hp) (minor310Cell3Weight34Corner1Sound p hp) (minor310Cell3Weight34Corner2Sound p hp) (minor310Cell3Weight34Corner3Sound p hp)


private def minor310Cell3Weight35Corner0 : MinorBoxPowers := ⟨⟨(3344106584195,3348812184411),(3344106584195,3348812184411)⟩,⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(5856833548958,5868074664380),(5856833548958,5868074664380)⟩,⟨(44352771918380,44369009689274),(44397511260265,44413776413854)⟩⟩
private theorem minor310Cell3Weight35Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (219545347/2000000000 : ℝ)≤minorWeight p (105541/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105541/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((219545347/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight35Corner0.range
    (RatInterval.point (105541/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight35Corner1 : MinorBoxPowers := ⟨⟨(3344106584195,3348812184411),(3344106584195,3348812184411)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(7665624344459,7672931850065),(7665624344459,7672931850065)⟩,⟨(69733646136520,69766933276785),(69798474719384,69831808750755)⟩⟩
private theorem minor310Cell3Weight35Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (219545347/2000000000 : ℝ)≤minorWeight p (105541/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105541/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((219545347/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight35Corner1.range
    (RatInterval.point (105541/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight35Corner2 : MinorBoxPowers := ⟨⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(8537754030330,8542593067438),(8537754030330,8542593067438)⟩,⟨(65086768880027,65116734370846),(65124057111280,65154048939046)⟩⟩
private theorem minor310Cell3Weight35Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (219545347/2000000000 : ℝ)≤minorWeight p (147941/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (147941/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((219545347/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight35Corner2.range
    (RatInterval.point (147941/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight35Corner3 : MinorBoxPowers := ⟨⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(11170058013602,11174504891566),(11170058013602,11174504891566)⟩,⟨(94178245524351,94230159256990),(94234084232775,94286042478219)⟩⟩
private theorem minor310Cell3Weight35Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (219545347/2000000000 : ℝ)≤minorWeight p (147941/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (147941/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((219545347/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight35Corner3.range
    (RatInterval.point (147941/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight35 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105541/150000:ℚ), (147941/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (219545347/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight35Corner0Sound p hp) (minor310Cell3Weight35Corner1Sound p hp) (minor310Cell3Weight35Corner2Sound p hp) (minor310Cell3Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell3Weight36Corner0 : MinorBoxPowers := ⟨⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(7517705771099,7525397813028),(7517705771099,7525397813028)⟩,⟨(40499531017489,40513453293065),(40521393858000,40535329024898)⟩⟩
private theorem minor310Cell3Weight36Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1364625477/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (147941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (147941/150000:ℚ))
  have h0 : (((1364625477/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (147941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight36Corner1 : MinorBoxPowers := ⟨⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(9839430793397,9840001681385),(9839430793397,9840001681385)⟩,⟨(65086768880027,65116734370846),(65124057111280,65154048939046)⟩⟩
private theorem minor310Cell3Weight36Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1364625477/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (147941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (147941/150000:ℚ))
  have h0 : (((1364625477/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (147941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight36Corner2 : MinorBoxPowers := ⟨⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(6714412311418,6717846493206),(6714412311418,6717846493206)⟩,⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(9839430793397,9840001681385),(9839430793397,9840001681385)⟩,⟨(65086768880027,65116734370846),(65124057111280,65154048939046)⟩⟩
private theorem minor310Cell3Weight36Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1364625477/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (147941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (147941/150000:ℚ))
  have h0 : (((1364625477/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (147941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight36Corner3 : MinorBoxPowers := ⟨⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(14228741406009,14235192966424),(14228741406009,14235192966424)⟩,⟨(9578457100508,9578986679249),(9578457100508,9578986679249)⟩,⟨(12866513571151,12878184021282),(12866513571151,12878184021282)⟩,⟨(94178245524351,94230159256990),(94234084232775,94286042478219)⟩⟩
private theorem minor310Cell3Weight36Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1364625477/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (147941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (147941/150000:ℚ))
  have h0 : (((1364625477/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (147941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight36 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105541/150000:ℚ), (147941/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1364625477/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105541/150000:ℚ), (147941/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight36Corner0Sound p hp) (minor310Cell3Weight36Corner1Sound p hp) (minor310Cell3Weight36Corner2Sound p hp) (minor310Cell3Weight36Corner3Sound p hp)


private theorem minor310Cell3Weight37First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (62459/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (62459/150000 : ℝ)
  have h2 : (⟨(62459/150000:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62459/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (654479013197/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(7260147352207/1250000000000:ℚ), (58212663791901/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) (right:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7260147352207/1250000000000:ℚ), (29433571402549/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64586270845233/10000000000000:ℚ), (6569573137049/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(652189405923/10000000000000:ℚ), (654479013197/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) (right:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(536360567431/2000000000000:ℚ), (2693835618319/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30946217613457/5000000000000:ℚ), (12602785706667/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30946217613457/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight37Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((62459/150000 : ℝ)^p+(44/25 : ℝ)^p) (62459/150000 : ℝ) := by
  let v0 : ℝ := (62459/150000 : ℝ)
  have h0 : (⟨(62459/150000:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62459/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(652189405923/10000000000000:ℚ), (654479013197/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) (right:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(7260147352207/1250000000000:ℚ), (58212663791901/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) (right:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58733368223579/10000000000000:ℚ), (29433571402549/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(65311505464619/10000000000000:ℚ), (6569573137049/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(536360567431/2000000000000:ℚ), (2693835618319/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(626176698463/100000000000:ℚ), (12602785706667/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (626176698463/100000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight37Data : MinorBoxPowers := ⟨⟨(652189405923,654479013197),(652189405923,654479013197)⟩,⟨(652189405923,654479013197),(652189405923,654479013197)⟩,⟨(58081178817656,58212663791901),(58081178817656,58212663791901)⟩,⟨(1414921706903,1424873728730),(1414921706903,1424873728730)⟩,⟨(198952583451452,199098838089674),(199718380345679,199865386619061)⟩⟩

private theorem minor310Cell3Weight37 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(1790469/250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight37First p hp y hy)
  have boundY : minorWeight p (62459/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (62459/150000 : ℝ) (62459/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (62459/150000 : ℝ) y,minorWeight_swap p (62459/150000 : ℝ) (62459/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(62459/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (62459/150000:ℚ)) (RatInterval.point_contains (62459/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell3Weight37Data.range (RatInterval.point (62459/150000:ℚ)) (RatInterval.point (62459/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((1790469/250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight38First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (62459/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (62459/150000 : ℝ)
  have h2 : (⟨(62459/150000:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62459/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(7260147352207/1250000000000:ℚ), (24683277217213/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) (right:=powerIntervalFromScaled (56/25:ℚ) (123018898212196,123416386086065)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7260147352207/1250000000000:ℚ), (123416386086067/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(64586270845233/10000000000000:ℚ), (137732686872051/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(652189405923/10000000000000:ℚ), (654479013197/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) (right:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(536360567431/2000000000000:ℚ), (2693835618319/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(30946217613457/5000000000000:ℚ), (8440680252181/625000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (30946217613457/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight38Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((62459/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (62459/150000 : ℝ)
  have h0 : (⟨(62459/150000:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62459/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(652189405923/10000000000000:ℚ), (654479013197/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) (right:=powerIntervalFromScaled (62459/150000:ℚ) (652189405923,654479013197)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(652189405923/10000000000000:ℚ), (654479013199/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(362617309693/5000000000000:ℚ), (730398578731/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(7260147352207/1250000000000:ℚ), (58212663791901/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) (right:=powerIntervalFromScaled (44/25:ℚ) (58081178817656,58212663791901)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(238829807298201/10000000000000:ℚ), (47920664833493/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-238878089548079/10000000000000:ℚ), (-23809940871947/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-23809940871947/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight38Data : MinorBoxPowers := ⟨⟨(652189405923,654479013197),(652189405923,654479013197)⟩,⟨(58081178817656,58212663791901),(58081178817656,58212663791901)⟩,⟨(0,2),(0,2)⟩,⟨(7069005864341,7077799832925),(7069005864341,7077799832925)⟩,⟨(195298464637315,195441142764360),(196045750127138,196189158310778)⟩⟩

private theorem minor310Cell3Weight38 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(72481879/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight38First p hp y hy)
  have boundY : minorWeight p (62459/150000 : ℝ) y (0 : ℝ)≤minorWeight p (62459/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (62459/150000 : ℝ) y,minorWeight_swap p (62459/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(62459/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (62459/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight38Data.range (RatInterval.point (62459/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((72481879/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight39Corner0 : MinorBoxPowers := ⟨⟨(4496129930183,4500745985906),(4496129930183,4500745985906)⟩,⟨(4496129930183,4500745985906),(4496129930183,4500745985906)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(5640627825506,5652215932935),(5640627825506,5652215932935)⟩,⟨(134566404472396,134652388938215),(134925054425270,135011356364223)⟩⟩
private theorem minor310Cell3Weight39Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (181723313/5000000000 : ℝ)≤minorWeight p (116059/150000 : ℝ) (116059/150000 : ℝ) (230459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (116059/150000:ℚ))
    (RatInterval.point_contains (116059/150000:ℚ)) (RatInterval.point_contains (230459/150000:ℚ))
  have h0 : (((181723313/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight39Corner0.range
    (RatInterval.point (116059/150000:ℚ)) (RatInterval.point (116059/150000:ℚ))
    (RatInterval.point (230459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight39Corner1 : MinorBoxPowers := ⟨⟨(4496129930183,4500745985906),(4496129930183,4500745985906)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(12119928474696,12128313568196),(12119928474696,12128313568196)⟩,⟨(332246994668212,332533138187445),(333184849044112,333472031261947)⟩⟩
private theorem minor310Cell3Weight39Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (181723313/5000000000 : ℝ)≤minorWeight p (116059/150000 : ℝ) (230459/150000 : ℝ) (230459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (116059/150000:ℚ))
    (RatInterval.point_contains (230459/150000:ℚ)) (RatInterval.point_contains (230459/150000:ℚ))
  have h0 : (((181723313/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight39Corner1.range
    (RatInterval.point (116059/150000:ℚ)) (RatInterval.point (230459/150000:ℚ))
    (RatInterval.point (230459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight39Corner2 : MinorBoxPowers := ⟨⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(4496129930183,4500745985906),(4496129930183,4500745985906)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(12119928474696,12128313568196),(12119928474696,12128313568196)⟩,⟨(332246994668212,332533138187445),(333184849044112,333472031261947)⟩⟩
private theorem minor310Cell3Weight39Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (181723313/5000000000 : ℝ)≤minorWeight p (230459/150000 : ℝ) (116059/150000 : ℝ) (230459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (230459/150000:ℚ))
    (RatInterval.point_contains (116059/150000:ℚ)) (RatInterval.point_contains (230459/150000:ℚ))
  have h0 : (((181723313/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight39Corner2.range
    (RatInterval.point (230459/150000:ℚ)) (RatInterval.point (116059/150000:ℚ))
    (RatInterval.point (230459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight39Corner3 : MinorBoxPowers := ⟨⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(38053579290478,38119002027341),(38053579290478,38119002027341)⟩,⟨(25988509281092,26077946384489),(25988509281092,26077946384489)⟩,⟨(595956446221292,596555352073700),(597677381506369,598278440733350)⟩⟩
private theorem minor310Cell3Weight39Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (181723313/5000000000 : ℝ)≤minorWeight p (230459/150000 : ℝ) (230459/150000 : ℝ) (230459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (230459/150000:ℚ))
    (RatInterval.point_contains (230459/150000:ℚ)) (RatInterval.point_contains (230459/150000:ℚ))
  have h0 : (((181723313/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight39Corner3.range
    (RatInterval.point (230459/150000:ℚ)) (RatInterval.point (230459/150000:ℚ))
    (RatInterval.point (230459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight39 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(116059/150000:ℚ), (230459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(116059/150000:ℚ), (230459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(116059/150000:ℚ), (230459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (181723313/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(116059/150000:ℚ), (230459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight39Corner0Sound p hp) (minor310Cell3Weight39Corner1Sound p hp) (minor310Cell3Weight39Corner2Sound p hp) (minor310Cell3Weight39Corner3Sound p hp)


private def minor310Cell3Weight40Corner0 : MinorBoxPowers := ⟨⟨(3103408881820,3108073807890),(3103408881820,3108073807890)⟩,⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(5593857040873,5605516348133),(5593857040873,5605516348133)⟩,⟨(44385052364055,44401309891068),(44433732758059,44450020089122)⟩⟩
private theorem minor310Cell3Weight40Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (257924287/2500000000 : ℝ)≤minorWeight p (34347/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34347/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((257924287/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight40Corner0.range
    (RatInterval.point (34347/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight40Corner1 : MinorBoxPowers := ⟨⟨(3103408881820,3108073807890),(3103408881820,3108073807890)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(7574897642071,7582442227860),(7574897642071,7582442227860)⟩,⟨(73311782295104,73347679323036),(73385765865496,73421717317507)⟩⟩
private theorem minor310Cell3Weight40Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (257924287/2500000000 : ℝ)≤minorWeight p (34347/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34347/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((257924287/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight40Corner1.range
    (RatInterval.point (34347/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight40Corner2 : MinorBoxPowers := ⟨⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(8533610627414,8538462171850),(8533610627414,8538462171850)⟩,⟨(67846830858013,67878759797616),(67888063804269,67920022288279)⟩⟩
private theorem minor310Cell3Weight40Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (257924287/2500000000 : ℝ)≤minorWeight p (50147/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (50147/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((257924287/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight40Corner2.range
    (RatInterval.point (50147/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight40Corner3 : MinorBoxPowers := ⟨⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(11549764930106,11555752416919),(11549764930106,11555752416919)⟩,⟨(101420391753529,101478144950936),(101485268362921,101543074460255)⟩⟩
private theorem minor310Cell3Weight40Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (257924287/2500000000 : ℝ)≤minorWeight p (50147/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (50147/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((257924287/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight40Corner3.range
    (RatInterval.point (50147/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight40 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34347/50000:ℚ), (50147/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (257924287/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight40Corner0Sound p hp) (minor310Cell3Weight40Corner1Sound p hp) (minor310Cell3Weight40Corner2Sound p hp) (minor310Cell3Weight40Corner3Sound p hp)


private def minor310Cell3Weight41Corner0 : MinorBoxPowers := ⟨⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(7234690418761,7243089022386),(7234690418761,7243089022386)⟩,⟨(39948035590584,39961633643495),(39970090516043,39983701499221)⟩⟩
private theorem minor310Cell3Weight41Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1305150179/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (50147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50147/50000:ℚ))
  have h0 : (((1305150179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight41Corner1 : MinorBoxPowers := ⟨⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(9796825159056,9797545962341),(9796825159056,9797545962341)⟩,⟨(67846830858013,67878759797616),(67888063804269,67920022288279)⟩⟩
private theorem minor310Cell3Weight41Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1305150179/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (50147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50147/50000:ℚ))
  have h0 : (((1305150179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight41Corner2 : MinorBoxPowers := ⟨⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(6364176137654,6367869086931),(6364176137654,6367869086931)⟩,⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(9796825159056,9797545962341),(9796825159056,9797545962341)⟩,⟨(67846830858013,67878759797616),(67888063804269,67920022288279)⟩⟩
private theorem minor310Cell3Weight41Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1305150179/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (50147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50147/50000:ℚ))
  have h0 : (((1305150179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight41Corner3 : MinorBoxPowers := ⟨⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(14830203862719,14837717717676),(14830203862719,14837717717676)⟩,⟨(10091777161779,10091895667660),(10091777161779,10091895667660)⟩,⟨(13252896186625,13266328984616),(13252896186625,13266328984616)⟩,⟨(101420391753529,101478144950936),(101485268362921,101543074460255)⟩⟩
private theorem minor310Cell3Weight41Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1305150179/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (50147/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50147/50000:ℚ))
  have h0 : (((1305150179/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50147/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight41 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34347/50000:ℚ), (50147/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1305150179/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34347/50000:ℚ), (50147/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight41Corner0Sound p hp) (minor310Cell3Weight41Corner1Sound p hp) (minor310Cell3Weight41Corner2Sound p hp) (minor310Cell3Weight41Corner3Sound p hp)


private theorem minor310Cell3Weight42First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (22403/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (22403/50000 : ℝ)
  have h2 : (⟨(22403/50000:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22403/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (822163467509/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(55055343032841/10000000000000:ℚ), (13794045875903/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) (right:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55055343032841/10000000000000:ℚ), (55998346971121/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61221541452519/10000000000000:ℚ), (15623538804943/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(819527478437/10000000000000:ℚ), (822163467509/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) (right:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(842474247833/2500000000000:ℚ), (846006208067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(57837516620251/10000000000000:ℚ), (1478106455711/250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (57837516620251/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight42Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22403/50000 : ℝ)^p+(173/100 : ℝ)^p) (22403/50000 : ℝ) := by
  let v0 : ℝ := (22403/50000 : ℝ)
  have h0 : (⟨(22403/50000:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22403/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(819527478437/10000000000000:ℚ), (822163467509/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) (right:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(55055343032841/10000000000000:ℚ), (13794045875903/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) (right:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(27937435255639/5000000000000:ℚ), (55998346971121/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62132856008541/10000000000000:ℚ), (15623538804943/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(842474247833/2500000000000:ℚ), (846006208067/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(58748831176273/10000000000000:ℚ), (1478106455711/250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (58748831176273/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight42Data : MinorBoxPowers := ⟨⟨(819527478437,822163467509),(819527478437,822163467509)⟩,⟨(819527478437,822163467509),(819527478437,822163467509)⟩,⟨(55055343032841,55176183503612),(55055343032841,55176183503612)⟩,⟨(1666411835892,1677149017776),(1666411835892,1677149017776)⟩,⟨(184051832475385,184183609777277),(184739611850658,184872051033535)⟩⟩

private theorem minor310Cell3Weight42 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(45561867/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight42First p hp y hy)
  have boundY : minorWeight p (22403/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (22403/50000 : ℝ) (22403/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (22403/50000 : ℝ) y,minorWeight_swap p (22403/50000 : ℝ) (22403/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22403/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (22403/50000:ℚ)) (RatInterval.point_contains (22403/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell3Weight42Data.range (RatInterval.point (22403/50000:ℚ)) (RatInterval.point (22403/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((45561867/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight43First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (22403/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (22403/50000 : ℝ)
  have h2 : (⟨(22403/50000:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22403/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(55055343032841/10000000000000:ℚ), (128640159834857/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) (right:=powerIntervalFromScaled (227/100:ℚ) (128219024254912,128640159834857)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(55055343032841/10000000000000:ℚ), (128640159834859/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(61221541452519/10000000000000:ℚ), (143562418375703/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(819527478437/10000000000000:ℚ), (822163467509/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) (right:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(842474247833/2500000000000:ℚ), (846006208067/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(57837516620251/10000000000000:ℚ), (140192521384371/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (57837516620251/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight43Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22403/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (22403/50000 : ℝ)
  have h0 : (⟨(22403/50000:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22403/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(819527478437/10000000000000:ℚ), (822163467509/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) (right:=powerIntervalFromScaled (22403/50000:ℚ) (819527478437,822163467509)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(819527478437/10000000000000:ℚ), (822163467511/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(911314556021/10000000000000:ℚ), (917534429743/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(55055343032841/10000000000000:ℚ), (13794045875903/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) (right:=powerIntervalFromScaled (173/100:ℚ) (55055343032841,55176183503612)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(113193785275521/5000000000000:ℚ), (227105171300867/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-113096928372423/5000000000000:ℚ), (-225470036121299/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-225470036121299/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight43Data : MinorBoxPowers := ⟨⟨(819527478437,822163467509),(819527478437,822163467509)⟩,⟨(55055343032841,55176183503612),(55055343032841,55176183503612)⟩,⟨(0,2),(0,2)⟩,⟨(7525764462677,7533435820990),(7525764462677,7533435820990)⟩,⟨(179607686985374,179735202831072),(180274465518963,180402619024902)⟩⟩

private theorem minor310Cell3Weight43 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(209719193/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22403/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight43First p hp y hy)
  have boundY : minorWeight p (22403/50000 : ℝ) y (0 : ℝ)≤minorWeight p (22403/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (22403/50000 : ℝ) y,minorWeight_swap p (22403/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(22403/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (22403/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight43Data.range (RatInterval.point (22403/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((209719193/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight44Corner0 : MinorBoxPowers := ⟨⟨(3703845867624,3708571227647),(3703845867624,3708571227647)⟩,⟨(3703845867624,3708571227647),(3703845867624,3708571227647)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(4909359128880,4921893823076),(4909359128880,4921893823076)⟩,⟨(144945557278782,145040821871192),(145372650678883,145468301149389)⟩⟩
private theorem minor310Cell3Weight44Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (153474349/5000000000 : ℝ)≤minorWeight p (36353/50000 : ℝ) (36353/50000 : ℝ) (79153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36353/50000:ℚ))
    (RatInterval.point_contains (36353/50000:ℚ)) (RatInterval.point_contains (79153/50000:ℚ))
  have h0 : (((153474349/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight44Corner0.range
    (RatInterval.point (36353/50000:ℚ)) (RatInterval.point (36353/50000:ℚ))
    (RatInterval.point (79153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight44Corner1 : MinorBoxPowers := ⟨⟨(3703845867624,3708571227647),(3703845867624,3708571227647)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(11692495243200,11699073579498),(11692495243200,11699073579498)⟩,⟨(379429321608926,379768492143449),(380586203183065,380926692818802)⟩⟩
private theorem minor310Cell3Weight44Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (153474349/5000000000 : ℝ)≤minorWeight p (36353/50000 : ℝ) (79153/50000 : ℝ) (79153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36353/50000:ℚ))
    (RatInterval.point_contains (79153/50000:ℚ)) (RatInterval.point_contains (79153/50000:ℚ))
  have h0 : (((153474349/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight44Corner1.range
    (RatInterval.point (36353/50000:ℚ)) (RatInterval.point (79153/50000:ℚ))
    (RatInterval.point (79153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight44Corner2 : MinorBoxPowers := ⟨⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(3703845867624,3708571227647),(3703845867624,3708571227647)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(11692495243200,11699073579498),(11692495243200,11699073579498)⟩,⟨(379429321608926,379768492143449),(380586203183065,380926692818802)⟩⟩
private theorem minor310Cell3Weight44Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (153474349/5000000000 : ℝ)≤minorWeight p (79153/50000 : ℝ) (36353/50000 : ℝ) (79153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79153/50000:ℚ))
    (RatInterval.point_contains (36353/50000:ℚ)) (RatInterval.point_contains (79153/50000:ℚ))
  have h0 : (((153474349/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight44Corner2.range
    (RatInterval.point (79153/50000:ℚ)) (RatInterval.point (36353/50000:ℚ))
    (RatInterval.point (79153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight44Corner3 : MinorBoxPowers := ⟨⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(41767245261609,41844060565863),(41767245261609,41844060565863)⟩,⟨(27776796884841,27879060998671),(27776796884841,27879060998671)⟩,⟨(696787258356473,697514285595149),(698939775391108,699669578872818)⟩⟩
private theorem minor310Cell3Weight44Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (153474349/5000000000 : ℝ)≤minorWeight p (79153/50000 : ℝ) (79153/50000 : ℝ) (79153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79153/50000:ℚ))
    (RatInterval.point_contains (79153/50000:ℚ)) (RatInterval.point_contains (79153/50000:ℚ))
  have h0 : (((153474349/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight44Corner3.range
    (RatInterval.point (79153/50000:ℚ)) (RatInterval.point (79153/50000:ℚ))
    (RatInterval.point (79153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight44 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36353/50000:ℚ), (79153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36353/50000:ℚ), (79153/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36353/50000:ℚ), (79153/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (153474349/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36353/50000:ℚ), (79153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight44Corner0Sound p hp) (minor310Cell3Weight44Corner1Sound p hp) (minor310Cell3Weight44Corner2Sound p hp) (minor310Cell3Weight44Corner3Sound p hp)


private def minor310Cell3Weight45Corner0 : MinorBoxPowers := ⟨⟨(2874756400007,2879360494547),(2874756400007,2879360494547)⟩,⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(5337386929119,5349411466351),(5337386929119,5349411466351)⟩,⟨(44545288130400,44561643809481),(44598003773010,44614391773950)⟩⟩
private theorem minor310Cell3Weight45Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (60499781/625000000 : ℝ)≤minorWeight p (100541/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100541/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((60499781/625000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight45Corner0.range
    (RatInterval.point (100541/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight45Corner1 : MinorBoxPowers := ⟨⟨(2874756400007,2879360494547),(2874756400007,2879360494547)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(7478869521690,7486660807961),(7478869521690,7486660807961)⟩,⟨(77138610836061,77177346640640),(77222529784724,77261328372948)⟩⟩
private theorem minor310Cell3Weight45Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (60499781/625000000 : ℝ)≤minorWeight p (100541/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100541/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((60499781/625000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight45Corner1.range
    (RatInterval.point (100541/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight45Corner2 : MinorBoxPowers := ⟨⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(8523979112487,8528859702952),(8523979112487,8528859702952)⟩,⟨(70828654127004,70862735274613),(70878234450888,70912351648963)⟩⟩
private theorem minor310Cell3Weight45Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (60499781/625000000 : ℝ)≤minorWeight p (152941/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (152941/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((60499781/625000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight45Corner2.range
    (RatInterval.point (152941/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight45Corner3 : MinorBoxPowers := ⟨⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(11936393391370,11943995898090),(11936393391370,11943995898090)⟩,⟨(109106480417431,109170570074774),(109186347806257,109250504022660)⟩⟩
private theorem minor310Cell3Weight45Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (60499781/625000000 : ℝ)≤minorWeight p (152941/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (152941/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((60499781/625000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight45Corner3.range
    (RatInterval.point (152941/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight45 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100541/150000:ℚ), (152941/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (60499781/625000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight45Corner0Sound p hp) (minor310Cell3Weight45Corner1Sound p hp) (minor310Cell3Weight45Corner2Sound p hp) (minor310Cell3Weight45Corner3Sound p hp)


private def minor310Cell3Weight46Corner0 : MinorBoxPowers := ⟨⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(6957657435652,6966709327101),(6957657435652,6966709327101)⟩,⟨(39525408684662,39538759541981),(39550760073728,39564125727933)⟩⟩
private theorem minor310Cell3Weight46Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (124901757/1000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (152941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (152941/150000:ℚ))
  have h0 : (((124901757/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (152941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight46Corner1 : MinorBoxPowers := ⟨⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(9749229881380,9750117374171),(9749229881380,9750117374171)⟩,⟨(70828654127004,70862735274613),(70878234450888,70912351648963)⟩⟩
private theorem minor310Cell3Weight46Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (124901757/1000000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (152941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (152941/150000:ℚ))
  have h0 : (((124901757/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (152941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight46Corner2 : MinorBoxPowers := ⟨⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(6026558443065,6030477436058),(6026558443065,6030477436058)⟩,⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(9749229881380,9750117374171),(9749229881380,9750117374171)⟩,⟨(70828654127004,70862735274613),(70878234450888,70912351648963)⟩⟩
private theorem minor310Cell3Weight46Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (124901757/1000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (152941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (152941/150000:ℚ))
  have h0 : (((124901757/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (152941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight46Corner3 : MinorBoxPowers := ⟨⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(15448690734748,15457329705422),(15448690734748,15457329705422)⟩,⟨(10622884460759,10623709548104),(10622884460759,10623709548104)⟩,⟨(13645579906756,13660845501387),(13645579906756,13660845501387)⟩,⟨(109106480417431,109170570074774),(109186347806257,109250504022660)⟩⟩
private theorem minor310Cell3Weight46Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (124901757/1000000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (152941/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (152941/150000:ℚ))
  have h0 : (((124901757/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (152941/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight46 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100541/150000:ℚ), (152941/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (124901757/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100541/150000:ℚ), (152941/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight46Corner0Sound p hp) (minor310Cell3Weight46Corner1Sound p hp) (minor310Cell3Weight46Corner2Sound p hp) (minor310Cell3Weight46Corner3Sound p hp)


private theorem minor310Cell3Weight47First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (71959/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (71959/150000 : ℝ)
  have h2 : (⟨(71959/150000:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71959/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (254210158897/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(52138321212573/10000000000000:ℚ), (13062275750919/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) (right:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52138321212573/10000000000000:ℚ), (1664560738727/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57977813188381/10000000000000:ℚ), (59444793101419/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1013857384831/10000000000000:ℚ), (254210158897/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) (right:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(166759262657/400000000000:ℚ), (4185316056081/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(537924971323/100000000000:ℚ), (27637905767497/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (537924971323/100000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight47Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((71959/150000 : ℝ)^p+(17/10 : ℝ)^p) (71959/150000 : ℝ) := by
  let v0 : ℝ := (71959/150000 : ℝ)
  have h0 : (⟨(71959/150000:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71959/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1013857384831/10000000000000:ℚ), (254210158897/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) (right:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(52138321212573/10000000000000:ℚ), (13062275750919/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) (right:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(13288044649351/2500000000000:ℚ), (1664560738727/312500000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(59105222600313/10000000000000:ℚ), (59444793101419/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(166759262657/400000000000:ℚ), (4185316056081/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(6864988318029/1250000000000:ℚ), (27637905767497/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (6864988318029/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight47Data : MinorBoxPowers := ⟨⟨(1013857384831,1016840635588),(1013857384831,1016840635588)⟩,⟨(1013857384831,1016840635588),(1013857384831,1016840635588)⟩,⟨(52138321212573,52249103003676),(52138321212573,52249103003676)⟩,⟨(1940788885045,1952227137118),(1940788885045,1952227137118)⟩,⟨(170482824849332,170601676480869),(171100109027186,171219543062631)⟩⟩

private theorem minor310Cell3Weight47 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(114511661/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight47First p hp y hy)
  have boundY : minorWeight p (71959/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (71959/150000 : ℝ) (71959/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (71959/150000 : ℝ) y,minorWeight_swap p (71959/150000 : ℝ) (71959/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(71959/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (71959/150000:ℚ)) (RatInterval.point_contains (71959/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell3Weight47Data.range (RatInterval.point (71959/150000:ℚ)) (RatInterval.point (71959/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((114511661/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell3Weight48First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (71959/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (71959/150000 : ℝ)
  have h2 : (⟨(71959/150000:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71959/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(52138321212573/10000000000000:ℚ), (67006038319381/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) (right:=powerIntervalFromScaled (23/10:ℚ) (133566340042350,134012076638762)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(52138321212573/10000000000000:ℚ), (33503019159691/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(57977813188381/10000000000000:ℚ), (149557477528861/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1013857384831/10000000000000:ℚ), (254210158897/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) (right:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(166759262657/400000000000:ℚ), (4185316056081/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(537924971323/100000000000:ℚ), (36347123990609/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (537924971323/100000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight48Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((71959/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (71959/150000 : ℝ)
  have h0 : (⟨(71959/150000:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (71959/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1013857384831/10000000000000:ℚ), (254210158897/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) (right:=powerIntervalFromScaled (71959/150000:ℚ) (1013857384831,1016840635588)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1013857384831/10000000000000:ℚ), (101684063559/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(281852352983/2500000000000:ℚ), (1134794149319/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(52138321212573/10000000000000:ℚ), (13062275750919/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) (right:=powerIntervalFromScaled (17/10:ℚ) (52138321212573,52249103003676)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(2143927768261/100000000000:ℚ), (215057307963131/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-213929898551199/10000000000000:ℚ), (-213257982676781/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-213257982676781/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight48Data : MinorBoxPowers := ⟨⟨(1013857384831,1016840635588),(1013857384831,1016840635588)⟩,⟨(52138321212573,52249103003676),(52138321212573,52249103003676)⟩,⟨(0,2),(0,2)⟩,⟨(7964713244597,7971212250288),(7964713244597,7971212250288)⟩,⟨(165160256801670,165274109641734),(165754100467997,165868508961288)⟩⟩

private theorem minor310Cell3Weight48 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(120658753/2500000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (71959/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight48First p hp y hy)
  have boundY : minorWeight p (71959/150000 : ℝ) y (0 : ℝ)≤minorWeight p (71959/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (71959/150000 : ℝ) y,minorWeight_swap p (71959/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(71959/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (71959/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight48Data.range (RatInterval.point (71959/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((120658753/2500000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight49Corner0 : MinorBoxPowers := ⟨⟨(3012175797268,3016819137936),(3012175797268,3016819137936)⟩,⟨(3012175797268,3016819137936),(3012175797268,3016819137936)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(4233703413106,4246766182743),(4233703413106,4246766182743)⟩,⟨(157880319855248,157987404205991),(158386149022571,158493701039569)⟩⟩
private theorem minor310Cell3Weight49Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (64413849/2500000000 : ℝ)≤minorWeight p (102059/150000 : ℝ) (102059/150000 : ℝ) (244459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (102059/150000:ℚ))
    (RatInterval.point_contains (102059/150000:ℚ)) (RatInterval.point_contains (244459/150000:ℚ))
  have h0 : (((64413849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight49Corner0.range
    (RatInterval.point (102059/150000:ℚ)) (RatInterval.point (102059/150000:ℚ))
    (RatInterval.point (244459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight49Corner1 : MinorBoxPowers := ⟨⟨(3012175797268,3016819137936),(3012175797268,3016819137936)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(11217621998686,11222259339001),(11217621998686,11222259339001)⟩,⟨(433555069823010,433956842970339),(434969633440793,435373065947508)⟩⟩
private theorem minor310Cell3Weight49Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (64413849/2500000000 : ℝ)≤minorWeight p (102059/150000 : ℝ) (244459/150000 : ℝ) (244459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (102059/150000:ℚ))
    (RatInterval.point_contains (244459/150000:ℚ)) (RatInterval.point_contains (244459/150000:ℚ))
  have h0 : (((64413849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight49Corner1.range
    (RatInterval.point (102059/150000:ℚ)) (RatInterval.point (244459/150000:ℚ))
    (RatInterval.point (244459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight49Corner2 : MinorBoxPowers := ⟨⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(3012175797268,3016819137936),(3012175797268,3016819137936)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(11217621998686,11222259339001),(11217621998686,11222259339001)⟩,⟨(433555069823010,433956842970339),(434969633440793,435373065947508)⟩⟩
private theorem minor310Cell3Weight49Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (64413849/2500000000 : ℝ)≤minorWeight p (244459/150000 : ℝ) (102059/150000 : ℝ) (244459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (244459/150000:ℚ))
    (RatInterval.point_contains (102059/150000:ℚ)) (RatInterval.point_contains (244459/150000:ℚ))
  have h0 : (((64413849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight49Corner2.range
    (RatInterval.point (244459/150000:ℚ)) (RatInterval.point (102059/150000:ℚ))
    (RatInterval.point (244459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight49Corner3 : MinorBoxPowers := ⟨⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(45719468176773,45808875287955),(45719468176773,45808875287955)⟩,⟨(29630791498906,29746794327126),(29630791498906,29746794327126)⟩,⟨(810986227420813,811862687438241),(813650238251530,814530233766924)⟩⟩
private theorem minor310Cell3Weight49Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (64413849/2500000000 : ℝ)≤minorWeight p (244459/150000 : ℝ) (244459/150000 : ℝ) (244459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (244459/150000:ℚ))
    (RatInterval.point_contains (244459/150000:ℚ)) (RatInterval.point_contains (244459/150000:ℚ))
  have h0 : (((64413849/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight49Corner3.range
    (RatInterval.point (244459/150000:ℚ)) (RatInterval.point (244459/150000:ℚ))
    (RatInterval.point (244459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight49 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(102059/150000:ℚ), (244459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(102059/150000:ℚ), (244459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(102059/150000:ℚ), (244459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (64413849/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(102059/150000:ℚ), (244459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight49Corner0Sound p hp) (minor310Cell3Weight49Corner1Sound p hp) (minor310Cell3Weight49Corner2Sound p hp) (minor310Cell3Weight49Corner3Sound p hp)


private def minor310Cell3Weight50Corner0 : MinorBoxPowers := ⟨⟨(2657823461148,2662348261168),(2657823461148,2662348261168)⟩,⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(5087393031952,5099731122421),(5087393031952,5099731122421)⟩,⟨(44833055074194,44849587379756),(44889928950446,44906496218074)⟩⟩
private theorem minor310Cell3Weight50Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (22669103/250000000 : ℝ)≤minorWeight p (98041/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (98041/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((22669103/250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight50Corner0.range
    (RatInterval.point (98041/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight50Corner1 : MinorBoxPowers := ⟨⟨(2657823461148,2662348261168),(2657823461148,2662348261168)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(7377562831296,7385609599459),(7377562831296,7385609599459)⟩,⟨(81224844775268,81266663291320),(81319542472732,81361433039462)⟩⟩
private theorem minor310Cell3Weight50Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (22669103/250000000 : ℝ)≤minorWeight p (98041/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (98041/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((22669103/250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight50Corner1.range
    (RatInterval.point (98041/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight50Corner2 : MinorBoxPowers := ⟨⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(8508861419792,8513787522660),(8508861419792,8513787522660)⟩,⟨(74044195323139,74080631937419),(74102791583841,74139271444603)⟩⟩
private theorem minor310Cell3Weight50Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (22669103/250000000 : ℝ)≤minorWeight p (155441/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (155441/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((22669103/250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight50Corner2.range
    (RatInterval.point (155441/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight50Corner3 : MinorBoxPowers := ⟨⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(12329965903232,12339258900001),(12329965903232,12339258900001)⟩,⟨(117259517915265,117330474451196),(117356042445426,117427081133816)⟩⟩
private theorem minor310Cell3Weight50Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (22669103/250000000 : ℝ)≤minorWeight p (155441/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (155441/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((22669103/250000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight50Corner3.range
    (RatInterval.point (155441/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight50 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(98041/150000:ℚ), (155441/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (22669103/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight50Corner0Sound p hp) (minor310Cell3Weight50Corner1Sound p hp) (minor310Cell3Weight50Corner2Sound p hp) (minor310Cell3Weight50Corner3Sound p hp)


private def minor310Cell3Weight51Corner0 : MinorBoxPowers := ⟨⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(6686582591102,6696235538749),(6686582591102,6696235538749)⟩,⟨(39231136925053,39244316317509),(39259788029392,39272984092353)⟩⟩
private theorem minor310Cell3Weight51Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1196025921/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (155441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155441/150000:ℚ))
  have h0 : (((1196025921/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight51Corner1 : MinorBoxPowers := ⟨⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(9696652663295,9697723328548),(9696652663295,9697723328548)⟩,⟨(74044195323139,74080631937419),(74102791583841,74139271444603)⟩⟩
private theorem minor310Cell3Weight51Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1196025921/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (155441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155441/150000:ℚ))
  have h0 : (((1196025921/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight51Corner2 : MinorBoxPowers := ⟨⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(5701315275564,5705429084757),(5701315275564,5705429084757)⟩,⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(9696652663295,9697723328548),(9696652663295,9697723328548)⟩,⟨(74044195323139,74080631937419),(74102791583841,74139271444603)⟩⟩
private theorem minor310Cell3Weight51Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1196025921/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (155441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155441/150000:ℚ))
  have h0 : (((1196025921/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight51Corner3 : MinorBoxPowers := ⟨⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(16084452397136,16094281139163),(16084452397136,16094281139163)⟩,⟨(11172647364443,11174239845830),(11172647364443,11174239845830)⟩,⟨(14044583290541,14061753009335),(14044583290541,14061753009335)⟩,⟨(117259517915265,117330474451196),(117356042445426,117427081133816)⟩⟩
private theorem minor310Cell3Weight51Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1196025921/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (155441/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155441/150000:ℚ))
  have h0 : (((1196025921/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155441/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight51 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(98041/150000:ℚ), (155441/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1196025921/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(98041/150000:ℚ), (155441/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight51Corner0Sound p hp) (minor310Cell3Weight51Corner1Sound p hp) (minor310Cell3Weight51Corner2Sound p hp) (minor310Cell3Weight51Corner3Sound p hp)


private theorem minor310Cell3Weight52First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (76709/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (76709/150000 : ℝ)
  have h2 : (⟨(76709/150000:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76709/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1240639925903/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(49328017131431/10000000000000:ℚ), (49429307274393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) (right:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49328017131431/10000000000000:ℚ), (6333743400037/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54852755050151/10000000000000:ℚ), (56547661075531/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1237316412307/10000000000000:ℚ), (1240639925903/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) (right:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2543922543703/5000000000000:ℚ), (5106473935017/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24873140557567/5000000000000:ℚ), (82335705581/16000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24873140557567/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight52Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((76709/150000 : ℝ)^p+(167/100 : ℝ)^p) (76709/150000 : ℝ) := by
  let v0 : ℝ := (76709/150000 : ℝ)
  have h0 : (⟨(76709/150000:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76709/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1237316412307/10000000000000:ℚ), (1240639925903/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) (right:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(49328017131431/10000000000000:ℚ), (49429307274393/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) (right:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25282666771869/5000000000000:ℚ), (6333743400037/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(14057162725159/2500000000000:ℚ), (56547661075531/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2543922543703/5000000000000:ℚ), (5106473935017/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(51122176965619/10000000000000:ℚ), (82335705581/16000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (51122176965619/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight52Data : MinorBoxPowers := ⟨⟨(1237316412307,1240639925903),(1237316412307,1240639925903)⟩,⟨(1237316412307,1240639925903),(1237316412307,1240639925903)⟩,⟨(49328017131431,49429307274393),(49328017131431,49429307274393)⟩,⟨(2238418562873,2250459793115),(2238418562873,2250459793115)⟩,⟨(158181759801528,158289122801795),(158735423335144,158843298506994)⟩⟩

private theorem minor310Cell3Weight52 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(284541/20000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight52First p hp y hy)
  have boundY : minorWeight p (76709/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (76709/150000 : ℝ) (76709/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (76709/150000 : ℝ) y,minorWeight_swap p (76709/150000 : ℝ) (76709/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(76709/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (76709/150000:ℚ)) (RatInterval.point_contains (76709/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell3Weight52Data.range (RatInterval.point (76709/150000:ℚ)) (RatInterval.point (76709/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((284541/20000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight53First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (76709/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (76709/150000 : ℝ)
  have h2 : (⟨(76709/150000:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76709/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(49328017131431/10000000000000:ℚ), (69767161552837/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) (right:=powerIntervalFromScaled (233/100:ℚ) (139063010267834,139534323105674)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(49328017131431/10000000000000:ℚ), (34883580776419/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54852755050151/10000000000000:ℚ), (31144060917187/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1237316412307/10000000000000:ℚ), (1240639925903/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) (right:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2543922543703/5000000000000:ℚ), (5106473935017/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(24873140557567/5000000000000:ℚ), (150632459498529/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (24873140557567/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight53Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((76709/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (76709/150000 : ℝ)
  have h0 : (⟨(76709/150000:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76709/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1237316412307/10000000000000:ℚ), (1240639925903/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) (right:=powerIntervalFromScaled (76709/150000:ℚ) (1237316412307,1240639925903)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1237316412307/10000000000000:ℚ), (248127985181/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(275179170097/2000000000000:ℚ), (138455415731/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(49328017131431/10000000000000:ℚ), (49429307274393/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) (right:=powerIntervalFromScaled (167/100:ℚ) (49328017131431,49429307274393)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(50709201611111/2500000000000:ℚ), (101725514370701/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-202075132890917/10000000000000:ℚ), (-100726126143567/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-100726126143567/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight53Data : MinorBoxPowers := ⟨⟨(1237316412307,1240639925903),(1237316412307,1240639925903)⟩,⟨(49328017131431,49429307274393),(49328017131431,49429307274393)⟩,⟨(0,2),(0,2)⟩,⟨(8385370014936,8390664283772),(8385370014936,8390664283772)⟩,⟨(151890967763503,151992545296051),(152418848423862,152520909006731)⟩⟩

private theorem minor310Cell3Weight53 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(552413643/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (76709/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight53First p hp y hy)
  have boundY : minorWeight p (76709/150000 : ℝ) y (0 : ℝ)≤minorWeight p (76709/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (76709/150000 : ℝ) y,minorWeight_swap p (76709/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(76709/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (76709/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight53Data.range (RatInterval.point (76709/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((552413643/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight54Corner0 : MinorBoxPowers := ⟨⟨(2413940586059,2418348962198),(2413940586059,2418348962198)⟩,⟨(2413940586059,2418348962198),(2413940586059,2418348962198)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(3612810848725,3626018441288),(3612810848725,3626018441288)⟩,⟨(173557950092844,173679708499795),(174154844514421,174277168698958)⟩⟩
private theorem minor310Cell3Weight54Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (20730259/1000000000 : ℝ)≤minorWeight p (95059/150000 : ℝ) (95059/150000 : ℝ) (251459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (95059/150000:ℚ))
    (RatInterval.point_contains (95059/150000:ℚ)) (RatInterval.point_contains (251459/150000:ℚ))
  have h0 : (((20730259/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight54Corner0.range
    (RatInterval.point (95059/150000:ℚ)) (RatInterval.point (95059/150000:ℚ))
    (RatInterval.point (251459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight54Corner1 : MinorBoxPowers := ⟨⟨(2413940586059,2418348962198),(2413940586059,2418348962198)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(10695991101130,10698580148800),(10695991101130,10698580148800)⟩,⟨(495319494122680,495794729854454),(497036018907380,497513324502269)⟩⟩
private theorem minor310Cell3Weight54Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (20730259/1000000000 : ℝ)≤minorWeight p (95059/150000 : ℝ) (251459/150000 : ℝ) (251459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (95059/150000:ℚ))
    (RatInterval.point_contains (251459/150000:ℚ)) (RatInterval.point_contains (251459/150000:ℚ))
  have h0 : (((20730259/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight54Corner1.range
    (RatInterval.point (95059/150000:ℚ)) (RatInterval.point (251459/150000:ℚ))
    (RatInterval.point (251459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight54Corner2 : MinorBoxPowers := ⟨⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(2413940586059,2418348962198),(2413940586059,2418348962198)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(10695991101130,10698580148800),(10695991101130,10698580148800)⟩,⟨(495319494122680,495794729854454),(497036018907380,497513324502269)⟩⟩
private theorem minor310Cell3Weight54Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (20730259/1000000000 : ℝ)≤minorWeight p (251459/150000 : ℝ) (95059/150000 : ℝ) (251459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (251459/150000:ℚ))
    (RatInterval.point_contains (95059/150000:ℚ)) (RatInterval.point_contains (251459/150000:ℚ))
  have h0 : (((20730259/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight54Corner2.range
    (RatInterval.point (251459/150000:ℚ)) (RatInterval.point (95059/150000:ℚ))
    (RatInterval.point (251459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight54Corner3 : MinorBoxPowers := ⟨⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(49918080699784,50021347006387),(49918080699784,50021347006387)⟩,⟨(31550922172057,31681596959497),(31550922172057,31681596959497)⟩,⟨(939865576492654,940915420579640),(943131716375735,944186013672547)⟩⟩
private theorem minor310Cell3Weight54Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (20730259/1000000000 : ℝ)≤minorWeight p (251459/150000 : ℝ) (251459/150000 : ℝ) (251459/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (251459/150000:ℚ))
    (RatInterval.point_contains (251459/150000:ℚ)) (RatInterval.point_contains (251459/150000:ℚ))
  have h0 : (((20730259/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight54Corner3.range
    (RatInterval.point (251459/150000:ℚ)) (RatInterval.point (251459/150000:ℚ))
    (RatInterval.point (251459/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight54 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(95059/150000:ℚ), (251459/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(95059/150000:ℚ), (251459/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(95059/150000:ℚ), (251459/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (20730259/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(95059/150000:ℚ), (251459/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight54Corner0Sound p hp) (minor310Cell3Weight54Corner1Sound p hp) (minor310Cell3Weight54Corner2Sound p hp) (minor310Cell3Weight54Corner3Sound p hp)


private def minor310Cell3Weight55Corner0 : MinorBoxPowers := ⟨⟨(2452285325841,2456714025724),(2452285325841,2456714025724)⟩,⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(4843844710007,4856445977249),(4843844710007,4856445977249)⟩,⟨(45248364420525,45265152435892),(45309548332708,45326374098995)⟩⟩
private theorem minor310Cell3Weight55Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (424048221/5000000000 : ℝ)≤minorWeight p (31847/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31847/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((424048221/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight55Corner0.range
    (RatInterval.point (31847/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight55Corner1 : MinorBoxPowers := ⟨⟨(2452285325841,2456714025724),(2452285325841,2456714025724)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(7271002139500,7279312270752),(7271002139500,7279312270752)⟩,⟨(85581570308743,85626731245526),(85687956131741,85733199380063)⟩⟩
private theorem minor310Cell3Weight55Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (424048221/5000000000 : ℝ)≤minorWeight p (31847/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31847/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((424048221/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight55Corner1.range
    (RatInterval.point (31847/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight55Corner2 : MinorBoxPowers := ⟨⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(8488260591614,8493248559535),(8488260591614,8493248559535)⟩,⟨(77504016597825,77543025942980),(77572358148152,77611418700472)⟩⟩
private theorem minor310Cell3Weight55Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (424048221/5000000000 : ℝ)≤minorWeight p (52647/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52647/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((424048221/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight55Corner2.range
    (RatInterval.point (52647/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight55Corner3 : MinorBoxPowers := ⟨⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(12730504724563,12741564731578),(12730504724563,12741564731578)⟩,⟨(125900973137715,125979360036188),(126015943235600,126094429997503)⟩⟩
private theorem minor310Cell3Weight55Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (424048221/5000000000 : ℝ)≤minorWeight p (52647/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52647/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((424048221/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight55Corner3.range
    (RatInterval.point (52647/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight55 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31847/50000:ℚ), (52647/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (424048221/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight55Corner0Sound p hp) (minor310Cell3Weight55Corner1Sound p hp) (minor310Cell3Weight55Corner2Sound p hp) (minor310Cell3Weight55Corner3Sound p hp)


private def minor310Cell3Weight56Corner0 : MinorBoxPowers := ⟨⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(6421441323756,6431644149126),(6421441323756,6431644149126)⟩,⟨(39063643032854,39076725072875),(39095625732461,39108726348162)⟩⟩
private theorem minor310Cell3Weight56Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1145960587/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (52647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52647/50000:ℚ))
  have h0 : (((1145960587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight56Corner1 : MinorBoxPowers := ⟨⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(9639102076753,9640372073564),(9639102076753,9640372073564)⟩,⟨(77504016597825,77543025942980),(77572358148152,77611418700472)⟩⟩
private theorem minor310Cell3Weight56Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1145960587/10000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (52647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52647/50000:ℚ))
  have h0 : (((1145960587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight56Corner2 : MinorBoxPowers := ⟨⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(5388203181982,5392482055971),(5388203181982,5392482055971)⟩,⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(9639102076753,9640372073564),(9639102076753,9640372073564)⟩,⟨(77504016597825,77543025942980),(77572358148152,77611418700472)⟩⟩
private theorem minor310Cell3Weight56Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1145960587/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (52647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52647/50000:ℚ))
  have h0 : (((1145960587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight56Corner3 : MinorBoxPowers := ⟨⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(16737739590974,16748824610313),(16737739590974,16748824610313)⟩,⟨(11741405281951,11743828312278),(11741405281951,11743828312278)⟩,⟨(14449924710055,14469070752442),(14449924710055,14469070752442)⟩,⟨(125900973137715,125979360036188),(126015943235600,126094429997503)⟩⟩
private theorem minor310Cell3Weight56Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (1145960587/10000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (52647/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52647/50000:ℚ))
  have h0 : (((1145960587/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52647/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight56 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31847/50000:ℚ), (52647/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1145960587/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31847/50000:ℚ), (52647/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight56Corner0Sound p hp) (minor310Cell3Weight56Corner1Sound p hp) (minor310Cell3Weight56Corner2Sound p hp) (minor310Cell3Weight56Corner3Sound p hp)


private theorem minor310Cell3Weight57First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27153/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27153/50000 : ℝ)
  have h2 : (⟨(27153/50000:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27153/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (1495706569369/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(728474042241/156250000000:ℚ), (46714685623611/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) (right:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(728474042241/156250000000:ℚ), (2410519609649/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51844040638207/10000000000000:ℚ), (26901398843683/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(46626821823/312500000000:ℚ), (1495706569369/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) (right:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6135343722757/10000000000000:ℚ), (6156328239523/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11421928099671/2500000000000:ℚ), (47667453964609/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11421928099671/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight57Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27153/50000 : ℝ)^p+(41/25 : ℝ)^p) (27153/50000 : ℝ) := by
  let v0 : ℝ := (27153/50000 : ℝ)
  have h0 : (⟨(27153/50000:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27153/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(46626821823/312500000000:ℚ), (1495706569369/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) (right:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(728474042241/156250000000:ℚ), (46714685623611/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) (right:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(300714981261/62500000000:ℚ), (2410519609649/500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(53503209465957/10000000000000:ℚ), (26901398843683/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6135343722757/10000000000000:ℚ), (6156328239523/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(23673440613217/5000000000000:ℚ), (47667453964609/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (23673440613217/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell3Weight57Data : MinorBoxPowers := ⟨⟨(1492058298336,1495706569369),(1492058298336,1495706569369)⟩,⟨(1492058298336,1495706569369),(1492058298336,1495706569369)⟩,⟨(46622338703424,46714685623611),(46622338703424,46714685623611)⟩,⟨(2559648459635,2572181090546),(2559648459635,2572181090546)⟩,⟨(147087036982797,147184239494761),(147583337180171,147680989914751)⟩⟩

private theorem minor310Cell3Weight57 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(34974953/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight57First p hp y hy)
  have boundY : minorWeight p (27153/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27153/50000 : ℝ) (27153/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27153/50000 : ℝ) y,minorWeight_swap p (27153/50000 : ℝ) (27153/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27153/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell3Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27153/50000:ℚ)) (RatInterval.point_contains (27153/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell3Weight57Data.range (RatInterval.point (27153/50000:ℚ)) (RatInterval.point (27153/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((34974953/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell3Weight58First (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27153/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27153/50000 : ℝ)
  have h2 : (⟨(27153/50000:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27153/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(728474042241/156250000000:ℚ), (145209089154591/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) (right:=powerIntervalFromScaled (59/25:ℚ) (144711202789498,145209089154591)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(728474042241/156250000000:ℚ), (145209089154593/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(51844040638207/10000000000000:ℚ), (81026671748263/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(46626821823/312500000000:ℚ), (1495706569369/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) (right:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6135343722757/10000000000000:ℚ), (6156328239523/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(11421928099671/2500000000000:ℚ), (155917999773769/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (11421928099671/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell3Weight58Second (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27153/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27153/50000 : ℝ)
  have h0 : (⟨(27153/50000:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27153/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(139/125:ℚ), (279/250:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(514/125:ℚ), (1029/250:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(46626821823/312500000000:ℚ), (1495706569369/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) (right:=powerIntervalFromScaled (27153/50000:ℚ) (1492058298336,1495706569369)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(46626821823/312500000000:ℚ), (1495706569371/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1659168827749/10000000000000:ℚ), (1669208531419/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(728474042241/156250000000:ℚ), (46714685623611/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) (right:=powerIntervalFromScaled (41/25:ℚ) (46622338703424,46714685623611)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(191711056748479/10000000000000:ℚ), (192277646026783/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-95309238599517/5000000000000:ℚ), (-9502092410853/500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-9502092410853/500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell3Weight58Data : MinorBoxPowers := ⟨⟨(1492058298336,1495706569369),(1492058298336,1495706569369)⟩,⟨(46622338703424,46714685623611),(46622338703424,46714685623611)⟩,⟨(0,2),(0,2)⟩,⟨(8787308957899,8791381561640),(8787308957899,8791381561640)⟩,⟨(139736557809006,139827141267548),(140204876955430,140295879347075)⟩⟩

private theorem minor310Cell3Weight58 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(629139697/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell3Weight58First p hp y hy)
  have boundY : minorWeight p (27153/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27153/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27153/50000 : ℝ) y,minorWeight_swap p (27153/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27153/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell3Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell3Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27153/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell3Weight58Data.range (RatInterval.point (27153/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((629139697/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell3Weight59Corner0 : MinorBoxPowers := ⟨⟨(1902018074262,1906074668275),(1902018074262,1906074668275)⟩,⟨(1902018074262,1906074668275),(1902018074262,1906074668275)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(3045785523858,3058791384639),(3045785523858,3058791384639)⟩,⟨(192191677816691,192331328355700),(192894153898605,193034487932340)⟩⟩
private theorem minor310Cell3Weight59Corner0Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (78892263/5000000000 : ℝ)≤minorWeight p (29353/50000 : ℝ) (29353/50000 : ℝ) (86153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29353/50000:ℚ))
    (RatInterval.point_contains (29353/50000:ℚ)) (RatInterval.point_contains (86153/50000:ℚ))
  have h0 : (((78892263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight59Corner0.range
    (RatInterval.point (29353/50000:ℚ)) (RatInterval.point (29353/50000:ℚ))
    (RatInterval.point (86153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight59Corner1 : MinorBoxPowers := ⟨⟨(1902018074262,1906074668275),(1902018074262,1906074668275)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(10128403033243,10128867878065),(10128403033243,10128867878065)⟩,⟨(565461021457622,566021975097653),(567529934452071,568093450343263)⟩⟩
private theorem minor310Cell3Weight59Corner1Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (78892263/5000000000 : ℝ)≤minorWeight p (29353/50000 : ℝ) (86153/50000 : ℝ) (86153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29353/50000:ℚ))
    (RatInterval.point_contains (86153/50000:ℚ)) (RatInterval.point_contains (86153/50000:ℚ))
  have h0 : (((78892263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight59Corner1.range
    (RatInterval.point (29353/50000:ℚ)) (RatInterval.point (86153/50000:ℚ))
    (RatInterval.point (86153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight59Corner2 : MinorBoxPowers := ⟨⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(1902018074262,1906074668275),(1902018074262,1906074668275)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(10128403033243,10128867878065),(10128403033243,10128867878065)⟩,⟨(565461021457622,566021975097653),(567529934452071,568093450343263)⟩⟩
private theorem minor310Cell3Weight59Corner2Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (78892263/5000000000 : ℝ)≤minorWeight p (86153/50000 : ℝ) (29353/50000 : ℝ) (86153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86153/50000:ℚ))
    (RatInterval.point_contains (29353/50000:ℚ)) (RatInterval.point_contains (86153/50000:ℚ))
  have h0 : (((78892263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight59Corner2.range
    (RatInterval.point (86153/50000:ℚ)) (RatInterval.point (29353/50000:ℚ))
    (RatInterval.point (86153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell3Weight59Corner3 : MinorBoxPowers := ⟨⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(54370940661087,54489402827640),(54370940661087,54489402827640)⟩,⟨(33537608520491,33683909680305),(33537608520491,33683909680305)⟩,⟨(1084823797634182,1086073842011244),(1088794400948129,1090049999267648)⟩⟩
private theorem minor310Cell3Weight59Corner3Sound (p : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p) :
    (78892263/5000000000 : ℝ)≤minorWeight p (86153/50000 : ℝ) (86153/50000 : ℝ) (86153/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell3Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86153/50000:ℚ))
    (RatInterval.point_contains (86153/50000:ℚ)) (RatInterval.point_contains (86153/50000:ℚ))
  have h0 : (((78892263/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell3Weight59Corner3.range
    (RatInterval.point (86153/50000:ℚ)) (RatInterval.point (86153/50000:ℚ))
    (RatInterval.point (86153/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell3Weight59 (p x y z : ℝ) (hp : (⟨(389/125:ℚ), (779/250:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29353/50000:ℚ), (86153/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29353/50000:ℚ), (86153/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29353/50000:ℚ), (86153/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (78892263/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(389/125 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29353/50000:ℚ), (86153/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell3Weight59Corner0Sound p hp) (minor310Cell3Weight59Corner1Sound p hp) (minor310Cell3Weight59Corner2Sound p hp) (minor310Cell3Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((123041/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130441/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (319803411/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((123041/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130441/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (237488821/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((17309/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29209/150000 : ℚ) : ℝ))) (hy : (((17309/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29209/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(303649/400000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((17309/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29209/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((17309/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29209/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17309/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(49810483/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((165059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((181459/150000 : ℚ) : ℝ))) (hy : (((165059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((181459/150000 : ℚ) : ℝ))) (hz : (((165059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((181459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (111445883/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((120541/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((132941/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (764195901/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((120541/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((132941/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (14465909/80000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((12559/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((33959/150000 : ℚ) : ℝ))) (hy : (((12559/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((33959/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(2295947/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((12559/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((33959/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((12559/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((33959/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(12559/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(125378193/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((158059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((188459/150000 : ℚ) : ℝ))) (hy : (((158059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((188459/150000 : ℚ) : ℝ))) (hz : (((158059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((188459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (795623133/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((39347/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45147/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (2908623/20000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((39347/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45147/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (538219/3125000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((2603/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12903/50000 : ℚ) : ℝ))) (hy : (((2603/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((12903/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4155619/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((2603/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((12903/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((2603/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((12903/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2603/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(3861239/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((50353/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65153/50000 : ℚ) : ℝ))) (hy : (((50353/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65153/50000 : ℚ) : ℝ))) (hz : (((50353/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65153/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (142591723/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((115541/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((137941/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (276113487/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((115541/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((137941/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1641660551/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((3059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43459/150000 : ℚ) : ℝ))) (hy : (((3059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43459/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11639589/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((3059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43459/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((3059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3059/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(93586527/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((144059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((202459/150000 : ℚ) : ℝ))) (hy : (((144059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((202459/150000 : ℚ) : ℝ))) (hz : (((144059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((202459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (320677013/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((113041/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((140441/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (130764633/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((113041/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((140441/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (313184043/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((48209/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((48209/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(31747973/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((48209/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((48209/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(223920449/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((137059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209459/150000 : ℚ) : ℝ))) (hy : (((137059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209459/150000 : ℚ) : ℝ))) (hz : (((137059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (578394361/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((36847/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47647/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1235970283/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36847/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47647/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1494717061/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17653/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17653/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(42367597/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17653/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17653/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(132546009/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((43353/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72153/50000 : ℚ) : ℝ))) (hy : (((43353/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72153/50000 : ℚ) : ℝ))) (hz : (((43353/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72153/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (249664283/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((108041/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145441/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1165897879/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((108041/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145441/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (7138599/50000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57709/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((57709/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27759013/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((57709/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((57709/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(311109021/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((123059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((223459/150000 : ℚ) : ℝ))) (hy : (((123059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((223459/150000 : ℚ) : ℝ))) (hz : (((123059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((223459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (427545743/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((105541/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((147941/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (219545347/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((105541/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((147941/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1364625477/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62459/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((62459/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1790469/250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62459/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((62459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(72481879/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((116059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((230459/150000 : ℚ) : ℝ))) (hy : (((116059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((230459/150000 : ℚ) : ℝ))) (hz : (((116059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((230459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (181723313/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((34347/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50147/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (257924287/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((34347/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50147/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1305150179/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22403/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22403/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(45561867/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22403/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22403/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(209719193/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((36353/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79153/50000 : ℚ) : ℝ))) (hy : (((36353/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79153/50000 : ℚ) : ℝ))) (hz : (((36353/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79153/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (153474349/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((100541/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((152941/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (60499781/625000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((100541/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((152941/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (124901757/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71959/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((71959/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(114511661/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((71959/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((71959/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(120658753/2500000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((102059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((244459/150000 : ℚ) : ℝ))) (hy : (((102059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((244459/150000 : ℚ) : ℝ))) (hz : (((102059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((244459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (64413849/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((98041/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((155441/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (22669103/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((98041/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((155441/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1196025921/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76709/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((76709/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(284541/20000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((76709/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((76709/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(552413643/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((95059/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((251459/150000 : ℚ) : ℝ))) (hy : (((95059/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((251459/150000 : ℚ) : ℝ))) (hz : (((95059/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((251459/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (20730259/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((31847/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52647/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (424048221/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31847/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52647/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1145960587/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27153/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27153/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(34974953/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27153/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27153/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(629139697/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((389/125 : ℚ) : ℝ) ≤ p ∧ p ≤ ((779/250 : ℚ) : ℝ)))
    (hx : (((29353/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86153/50000 : ℚ) : ℝ))) (hy : (((29353/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86153/50000 : ℚ) : ℝ))) (hz : (((29353/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86153/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (78892263/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell3Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell3Weight59⟩

#print axioms solution
