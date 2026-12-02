-- Prove2me | solution 1 for Hlawka310.movingContactCell6Minors
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:07:57.568057+00:00
-- url     : https://prove2.me/submissions/50b4741d-e249-4c20-86b1-8427d7ab6848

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

private def minor310Cell6Weight0Corner0 : MinorBoxPowers := ⟨⟨(5324561821246,5328854893687),(5324561821246,5328854893687)⟩,⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(7832316931062,7839105844404),(7832316931062,7839105844404)⟩,⟨(47678490587988,47696639745696),(47695856968145,47714016970511)⟩⟩
private theorem minor310Cell6Weight0Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (319173479/2000000000 : ℝ)≤minorWeight p (122627/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight0Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (122627/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319173479/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight0Corner0.range
    (RatInterval.point (122627/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight0Corner1 : MinorBoxPowers := ⟨⟨(5324561821246,5328854893687),(5324561821246,5328854893687)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(8101918689903,8107968201711),(8101918689903,8107968201711)⟩,⟨(50680173946854,50700219980376),(50698127930823,50718185443189)⟩⟩
private theorem minor310Cell6Weight0Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (319173479/2000000000 : ℝ)≤minorWeight p (122627/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight0Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (122627/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319173479/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight0Corner1.range
    (RatInterval.point (122627/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight0Corner2 : MinorBoxPowers := ⟨⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(8367485410538,8372775560858),(8367485410538,8372775560858)⟩,⟨(51112520149520,51132843032440),(51128312732678,51148645745177)⟩⟩
private theorem minor310Cell6Weight0Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (319173479/2000000000 : ℝ)≤minorWeight p (130027/150000 : ℝ) (197/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight0Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (130027/150000:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319173479/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight0Corner2.range
    (RatInterval.point (130027/150000:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight0Corner3 : MinorBoxPowers := ⟨⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(8655508584730,8659941497788),(8655508584730,8659941497788)⟩,⟨(54198352096016,54220676426539),(54214681201421,54237016239039)⟩⟩
private theorem minor310Cell6Weight0Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (319173479/2000000000 : ℝ)≤minorWeight p (130027/150000 : ℝ) (203/200 : ℝ) (203/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight0Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (130027/150000:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (203/200:ℚ))
  have h0 : (((319173479/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight0Corner3.range
    (RatInterval.point (130027/150000:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (203/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight0 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(122627/150000:ℚ), (130027/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (319173479/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight0Corner0Sound p hp) (minor310Cell6Weight0Corner1Sound p hp) (minor310Cell6Weight0Corner2Sound p hp) (minor310Cell6Weight0Corner3Sound p hp)


private def minor310Cell6Weight1Corner0 : MinorBoxPowers := ⟨⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(9664783636263,9665952267228),(9664783636263,9665952267228)⟩,⟨(48100311134568,48118724138415),(48115570281994,48133992847295)⟩⟩
private theorem minor310Cell6Weight1Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1906513449/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (197/200 : ℝ) (130027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight1Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130027/150000:ℚ))
  have h0 : (((1906513449/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight1Corner0.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight1Corner1 : MinorBoxPowers := ⟨⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(9997462036548,9997471035283),(9997462036548,9997471035283)⟩,⟨(51112520149520,51132843032440),(51128312732678,51148645745177)⟩⟩
private theorem minor310Cell6Weight1Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1906513449/10000000000 : ℝ)≤minorWeight p (197/200 : ℝ) (203/200 : ℝ) (130027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight1Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (197/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130027/150000:ℚ))
  have h0 : (((1906513449/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight1Corner1.range
    (RatInterval.point (197/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight1Corner2 : MinorBoxPowers := ⟨⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(9538246217568,9538822865396),(9538246217568,9538822865396)⟩,⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(9997462036548,9997471035283),(9997462036548,9997471035283)⟩,⟨(51112520149520,51132843032440),(51128312732678,51148645745177)⟩⟩
private theorem minor310Cell6Weight1Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1906513449/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (197/200 : ℝ) (130027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight1Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (197/200:ℚ)) (RatInterval.point_contains (130027/150000:ℚ))
  have h0 : (((1906513449/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight1Corner2.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (197/200:ℚ))
    (RatInterval.point (130027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight1Corner3 : MinorBoxPowers := ⟨⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(10476106769620,10476730686978),(10476106769620,10476730686978)⟩,⟨(6395631941239,6399288554715),(6395631941239,6399288554715)⟩,⟨(10340360094698,10341591796968),(10340360094698,10341591796968)⟩,⟨(54198352096016,54220676426539),(54214681201421,54237016239039)⟩⟩
private theorem minor310Cell6Weight1Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1906513449/10000000000 : ℝ)≤minorWeight p (203/200 : ℝ) (203/200 : ℝ) (130027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight1Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (203/200:ℚ))
    (RatInterval.point_contains (203/200:ℚ)) (RatInterval.point_contains (130027/150000:ℚ))
  have h0 : (((1906513449/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight1Corner3.range
    (RatInterval.point (203/200:ℚ)) (RatInterval.point (203/200:ℚ))
    (RatInterval.point (130027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight1 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/200:ℚ), (203/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(122627/150000:ℚ), (130027/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1906513449/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(122627/150000:ℚ), (130027/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight1Corner0Sound p hp) (minor310Cell6Weight1Corner1Sound p hp) (minor310Cell6Weight1Corner2Sound p hp) (minor310Cell6Weight1Corner3Sound p hp)


private theorem minor310Cell6Weight2First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(197/100 : ℝ)^p) (29623/150000 : ℝ) := by
  let v0 : ℝ := (197/100 : ℝ)
  have h0 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v2 : ℝ := (29623/150000 : ℝ)
  have h2 : (⟨(29623/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29623/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(2509810987/2000000000000:ℚ), (15747079929/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17723/150000:ℚ) (12549054935,12656721871)) (right:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(41579809462369/5000000000000:ℚ), (651448946039/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) (right:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83172167979673/10000000000000:ℚ), (20862113353177/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1460711200143/156250000000:ℚ), (18825971089907/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62580953273/10000000000000:ℚ), (15747079929/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) (right:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(258083851297/10000000000000:ℚ), (65003945947/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23306375256341/2500000000000:ℚ), (46935885799119/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23306375256341/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight2Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((29623/150000 : ℝ)^p+(197/100 : ℝ)^p) (29623/150000 : ℝ) := by
  let v0 : ℝ := (29623/150000 : ℝ)
  have h0 : (⟨(29623/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29623/150000:ℚ)
  let v2 : ℝ := (197/100 : ℝ)
  have h2 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(62580953273/10000000000000:ℚ), (15747079929/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) (right:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(41579809462369/5000000000000:ℚ), (651448946039/78125000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) (right:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83222199878011/10000000000000:ℚ), (20862113353177/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(23385438165721/2500000000000:ℚ), (18825971089907/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(258083851297/10000000000000:ℚ), (65003945947/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(11660217109887/1250000000000:ℚ), (46935885799119/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (11660217109887/1250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight2Data : MinorBoxPowers := ⟨⟨(62580953273,62988319716),(62580953273,62988319716)⟩,⟨(62580953273,62988319716),(62580953273,62988319716)⟩,⟨(83159618924738,83385465092992),(83159618924738,83385465092992)⟩,⟨(257473911375,260836838917),(257473911375,260836838917)⟩,⟨(351929758273617,352235248338596),(353540223133213,353847504808218)⟩⟩

private theorem minor310Cell6Weight2 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p) : minorWeight p x y z≤(7411617/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(197/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight2First p hp y hy)
  have boundY : minorWeight p (29623/150000 : ℝ) y (197/100 : ℝ)≤minorWeight p (29623/150000 : ℝ) (29623/150000 : ℝ) (197/100 : ℝ) := by
    rw [minorWeight_swap p (29623/150000 : ℝ) y,minorWeight_swap p (29623/150000 : ℝ) (29623/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(29623/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight2Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight2Data) (by decide +kernel) hp
    (RatInterval.point_contains (29623/150000:ℚ)) (RatInterval.point_contains (29623/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ))
  have exactUpper : ((minor310Cell6Weight2Data.range (RatInterval.point (29623/150000:ℚ)) (RatInterval.point (29623/150000:ℚ)) (RatInterval.point (197/100:ℚ))).hi:ℝ)≤
      (((7411617/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight3First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17723/150000 : ℝ)^p) (29623/150000 : ℝ) := by
  let v0 : ℝ := (17723/150000 : ℝ)
  have h0 : (⟨(17723/150000:ℚ), (17723/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17723/150000:ℚ)
  let v2 : ℝ := (29623/150000 : ℝ)
  have h2 : (⟨(29623/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29623/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(41579809462369/5000000000000:ℚ), (9158990458627/1000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) (right:=powerIntervalFromScaled (203/100:ℚ) (91330875839737,91589904586270)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(2509810987/2000000000000:ℚ), (12656721871/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17723/150000:ℚ) (12549054935,12656721871)) (right:=powerIntervalFromScaled (17723/150000:ℚ) (12549054935,12656721871)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(83172167979673/10000000000000:ℚ), (91602561308141/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1460711200143/156250000000:ℚ), (100905946441/9765625000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62580953273/10000000000000:ℚ), (15747079929/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) (right:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(258083851297/10000000000000:ℚ), (65003945947/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(23306375256341/2500000000000:ℚ), (103069605304287/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (23306375256341/2500000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight3Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((29623/150000 : ℝ)^p+(17723/150000 : ℝ)^p) (197/100 : ℝ)≤0 := by
  let v0 : ℝ := (29623/150000 : ℝ)
  have h0 : (⟨(29623/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (29623/150000:ℚ)
  let v2 : ℝ := (17723/150000 : ℝ)
  have h2 : (⟨(17723/150000:ℚ), (17723/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17723/150000:ℚ)
  let v4 : ℝ := (197/100 : ℝ)
  have h4 : (⟨(197/100:ℚ), (197/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (197/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62580953273/10000000000000:ℚ), (15747079929/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) (right:=powerIntervalFromScaled (29623/150000:ℚ) (62580953273,62988319716)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(2509810987/2000000000000:ℚ), (12656721871/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17723/150000:ℚ) (12549054935,12656721871)) (right:=powerIntervalFromScaled (17723/150000:ℚ) (12549054935,12656721871)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(4695625513/625000000000:ℚ), (75645041587/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(3377845169/400000000000:ℚ), (85327606911/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(41579809462369/5000000000000:ℚ), (651448946039/78125000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) (right:=powerIntervalFromScaled (197/100:ℚ) (83159618924738,83385465092992)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(342950268445619/10000000000000:ℚ), (344215199903871/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-172065376887323/5000000000000:ℚ), (-85716235209677/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-85716235209677/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight3Data : MinorBoxPowers := ⟨⟨(62580953273,62988319716),(62580953273,62988319716)⟩,⟨(83159618924738,83385465092992),(83159618924738,83385465092992)⟩,⟨(12549054935,12656721871),(12549054935,12656721871)⟩,⟨(3447660700359,3460704378151),(3447660700359,3460704378151)⟩,⟨(351574674014102,351879769296525),(353182351418247,353489234813170)⟩⟩

private theorem minor310Cell6Weight3 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17723/150000 : ℝ)^p) : minorWeight p x y z≤(19686881/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(17723/150000:ℚ), (29623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(197/100:ℚ), (203/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17723/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight3First p hp y hy)
  have boundY : minorWeight p (29623/150000 : ℝ) y (17723/150000 : ℝ)≤minorWeight p (29623/150000 : ℝ) (197/100 : ℝ) (17723/150000 : ℝ) := by
    rw [minorWeight_swap p (29623/150000 : ℝ) y,minorWeight_swap p (29623/150000 : ℝ) (197/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(197/100 : ℝ)) (by norm_num : 0≤(29623/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight3Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight3Data) (by decide +kernel) hp
    (RatInterval.point_contains (29623/150000:ℚ)) (RatInterval.point_contains (197/100:ℚ)) (RatInterval.point_contains (17723/150000:ℚ))
  have exactUpper : ((minor310Cell6Weight3Data.range (RatInterval.point (29623/150000:ℚ)) (RatInterval.point (197/100:ℚ)) (RatInterval.point (17723/150000:ℚ))).hi:ℝ)≤
      (((19686881/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight4Corner0 : MinorBoxPowers := ⟨⟨(13589218889852,13594556301470),(13589218889852,13594556301470)⟩,⟨(13589218889852,13594556301470),(13589218889852,13594556301470)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(12469397277131,12479194363573),(12469397277131,12479194363573)⟩,⟨(127157083918706,127235896081456),(127273468235206,127352380922897)⟩⟩
private theorem minor310Cell6Weight4Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (442139723/5000000000 : ℝ)≤minorWeight p (165473/150000 : ℝ) (165473/150000 : ℝ) (181873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight4Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (165473/150000:ℚ))
    (RatInterval.point_contains (165473/150000:ℚ)) (RatInterval.point_contains (181873/150000:ℚ))
  have h0 : (((442139723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight4Corner0.range
    (RatInterval.point (165473/150000:ℚ)) (RatInterval.point (165473/150000:ℚ))
    (RatInterval.point (181873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight4Corner1 : MinorBoxPowers := ⟨⟨(13589218889852,13594556301470),(13589218889852,13594556301470)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(13866780685849,13882922469500),(13866780685849,13882922469500)⟩,⟨(149856281145381,149955163903287),(150024585391206,150123620265319)⟩⟩
private theorem minor310Cell6Weight4Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (442139723/5000000000 : ℝ)≤minorWeight p (165473/150000 : ℝ) (181873/150000 : ℝ) (181873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight4Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (165473/150000:ℚ))
    (RatInterval.point_contains (181873/150000:ℚ)) (RatInterval.point_contains (181873/150000:ℚ))
  have h0 : (((442139723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight4Corner1.range
    (RatInterval.point (165473/150000:ℚ)) (RatInterval.point (181873/150000:ℚ))
    (RatInterval.point (181873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight4Corner2 : MinorBoxPowers := ⟨⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(13589218889852,13594556301470),(13589218889852,13594556301470)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(13866780685849,13882922469500),(13866780685849,13882922469500)⟩,⟨(149856281145381,149955163903287),(150024585391206,150123620265319)⟩⟩
private theorem minor310Cell6Weight4Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (442139723/5000000000 : ℝ)≤minorWeight p (181873/150000 : ℝ) (165473/150000 : ℝ) (181873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight4Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (181873/150000:ℚ))
    (RatInterval.point_contains (165473/150000:ℚ)) (RatInterval.point_contains (181873/150000:ℚ))
  have h0 : (((442139723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight4Corner2.range
    (RatInterval.point (181873/150000:ℚ)) (RatInterval.point (165473/150000:ℚ))
    (RatInterval.point (181873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight4Corner3 : MinorBoxPowers := ⟨⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(18256051784023,18270127025593),(18256051784023,18270127025593)⟩,⟨(15420761911411,15444549598228),(15420761911411,15444549598228)⟩,⟨(174041004619026,174162194870576),(174266478990051,174387881261400)⟩⟩
private theorem minor310Cell6Weight4Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (442139723/5000000000 : ℝ)≤minorWeight p (181873/150000 : ℝ) (181873/150000 : ℝ) (181873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight4Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (181873/150000:ℚ))
    (RatInterval.point_contains (181873/150000:ℚ)) (RatInterval.point_contains (181873/150000:ℚ))
  have h0 : (((442139723/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight4Corner3.range
    (RatInterval.point (181873/150000:ℚ)) (RatInterval.point (181873/150000:ℚ))
    (RatInterval.point (181873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight4 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(165473/150000:ℚ), (181873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(165473/150000:ℚ), (181873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(165473/150000:ℚ), (181873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (442139723/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(165473/150000:ℚ), (181873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight4Corner0Sound p hp) (minor310Cell6Weight4Corner1Sound p hp) (minor310Cell6Weight4Corner2Sound p hp) (minor310Cell6Weight4Corner3Sound p hp)


private def minor310Cell6Weight5Corner0 : MinorBoxPowers := ⟨⟨(4992320244720,4996757108454),(4992320244720,4996757108454)⟩,⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(7521114635584,7528716153526),(7521114635584,7528716153526)⟩,⟨(46771711907673,46789296971960),(46793171750698,46810770115635)⟩⟩
private theorem minor310Cell6Weight5Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (152279963/1000000000 : ℝ)≤minorWeight p (120127/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight5Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (120127/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((152279963/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight5Corner0.range
    (RatInterval.point (120127/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight5Corner1 : MinorBoxPowers := ⟨⟨(4992320244720,4996757108454),(4992320244720,4996757108454)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(8047927982059,8054128142082),(8047927982059,8054128142082)⟩,⟨(52804960042334,52826375173513),(52828122859866,52849553032337)⟩⟩
private theorem minor310Cell6Weight5Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (152279963/1000000000 : ℝ)≤minorWeight p (120127/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight5Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (120127/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((152279963/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight5Corner1.range
    (RatInterval.point (120127/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight5Corner2 : MinorBoxPowers := ⟨⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(8402468674042,8407656550960),(8402468674042,8407656550960)⟩,⟨(52540694442481,52561938142530),(52559659659952,52580915652108)⟩⟩
private theorem minor310Cell6Weight5Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (152279963/1000000000 : ℝ)≤minorWeight p (132527/150000 : ℝ) (97/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight5Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (132527/150000:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((152279963/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight5Corner2.range
    (RatInterval.point (132527/150000:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight5Corner3 : MinorBoxPowers := ⟨⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(8991016097569,8994407792136),(8991016097569,8994407792136)⟩,⟨(58854390208757,58879814786281),(58874897662919,58900336099533)⟩⟩
private theorem minor310Cell6Weight5Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (152279963/1000000000 : ℝ)≤minorWeight p (132527/150000 : ℝ) (103/100 : ℝ) (103/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight5Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (132527/150000:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (103/100:ℚ))
  have h0 : (((152279963/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight5Corner3.range
    (RatInterval.point (132527/150000:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (103/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight5 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(120127/150000:ℚ), (132527/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (152279963/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight5Corner0Sound p hp) (minor310Cell6Weight5Corner1Sound p hp) (minor310Cell6Weight5Corner2Sound p hp) (minor310Cell6Weight5Corner3Sound p hp)


private def minor310Cell6Weight6Corner0 : MinorBoxPowers := ⟨⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(9335918085587,9338193280109),(9335918085587,9338193280109)⟩,⟨(46520128484075,46537557798172),(46537590382810,46555030496521)⟩⟩
private theorem minor310Cell6Weight6Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (226803797/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (97/100 : ℝ) (132527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight6Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (132527/150000:ℚ))
  have h0 : (((226803797/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight6Corner0.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (132527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight6Corner1 : MinorBoxPowers := ⟨⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(9989848584907,9989884564623),(9989848584907,9989884564623)⟩,⟨(52540694442481,52561938142530),(52559659659952,52580915652108)⟩⟩
private theorem minor310Cell6Weight6Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (226803797/1250000000 : ℝ)≤minorWeight p (97/100 : ℝ) (103/100 : ℝ) (132527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight6Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (132527/150000:ℚ))
  have h0 : (((226803797/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight6Corner1.range
    (RatInterval.point (97/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (132527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight6Corner2 : MinorBoxPowers := ⟨⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(9091216176023,9092323888464),(9091216176023,9092323888464)⟩,⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(9989848584907,9989884564623),(9989848584907,9989884564623)⟩,⟨(52540694442481,52561938142530),(52559659659952,52580915652108)⟩⟩
private theorem minor310Cell6Weight6Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (226803797/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (97/100 : ℝ) (132527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight6Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (97/100:ℚ)) (RatInterval.point_contains (132527/150000:ℚ))
  have h0 : (((226803797/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight6Corner2.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (97/100:ℚ))
    (RatInterval.point (132527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight6Corner3 : MinorBoxPowers := ⟨⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(10967395119815,10968691928735),(10967395119815,10968691928735)⟩,⟨(6788199566207,6791563243401),(6788199566207,6791563243401)⟩,⟨(10687055902669,10689583374072),(10687055902669,10689583374072)⟩,⟨(58854390208757,58879814786281),(58874897662919,58900336099533)⟩⟩
private theorem minor310Cell6Weight6Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (226803797/1250000000 : ℝ)≤minorWeight p (103/100 : ℝ) (103/100 : ℝ) (132527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight6Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (103/100:ℚ))
    (RatInterval.point_contains (103/100:ℚ)) (RatInterval.point_contains (132527/150000:ℚ))
  have h0 : (((226803797/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight6Corner3.range
    (RatInterval.point (103/100:ℚ)) (RatInterval.point (103/100:ℚ))
    (RatInterval.point (132527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight6 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/100:ℚ), (103/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(120127/150000:ℚ), (132527/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (226803797/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(120127/150000:ℚ), (132527/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight6Corner0Sound p hp) (minor310Cell6Weight6Corner1Sound p hp) (minor310Cell6Weight6Corner2Sound p hp) (minor310Cell6Weight6Corner3Sound p hp)


private theorem minor310Cell6Weight7First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(97/50 : ℝ)^p) (34373/150000 : ℝ) := by
  let v0 : ℝ := (97/50 : ℝ)
  have h0 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v2 : ℝ := (34373/150000 : ℝ)
  have h2 : (⟨(34373/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34373/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(4729083359/10000000000000:ℚ), (2505960331/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12973/150000:ℚ) (4729083359,4775613519)) (right:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(79267033299033/10000000000000:ℚ), (4967339329257/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) (right:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9908970297799/1250000000000:ℚ), (9947208460169/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5568841307363/625000000000:ℚ), (44881804572283/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(99649399957/10000000000000:ℚ), (2505960331/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) (right:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(205477062711/5000000000000:ℚ), (82756833971/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88687676747953/10000000000000:ℚ), (11169081877393/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88687676747953/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight7Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((34373/150000 : ℝ)^p+(97/50 : ℝ)^p) (34373/150000 : ℝ) := by
  let v0 : ℝ := (34373/150000 : ℝ)
  have h0 : (⟨(34373/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34373/150000:ℚ)
  let v2 : ℝ := (97/50 : ℝ)
  have h2 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(99649399957/10000000000000:ℚ), (2505960331/250000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) (right:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(79267033299033/10000000000000:ℚ), (4967339329257/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) (right:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(7936668269899/1000000000000:ℚ), (9947208460169/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1393877364901/156250000000:ℚ), (44881804572283/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(205477062711/5000000000000:ℚ), (82756833971/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(88794367183809/10000000000000:ℚ), (11169081877393/1250000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (88794367183809/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight7Data : MinorBoxPowers := ⟨⟨(99649399957,100238413240),(99649399957,100238413240)⟩,⟨(99649399957,100238413240),(99649399957,100238413240)⟩,⟨(79267033299033,79477429268112),(79267033299033,79477429268112)⟩,⟨(360117859293,364387650982),(360117859293,364387650982)⟩,⟨(325248658368456,325524734311872),(326704688029328,326982355756135)⟩⟩

private theorem minor310Cell6Weight7 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p) : minorWeight p x y z≤(11203357/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(97/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight7First p hp y hy)
  have boundY : minorWeight p (34373/150000 : ℝ) y (97/50 : ℝ)≤minorWeight p (34373/150000 : ℝ) (34373/150000 : ℝ) (97/50 : ℝ) := by
    rw [minorWeight_swap p (34373/150000 : ℝ) y,minorWeight_swap p (34373/150000 : ℝ) (34373/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(34373/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight7Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight7Data) (by decide +kernel) hp
    (RatInterval.point_contains (34373/150000:ℚ)) (RatInterval.point_contains (34373/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ))
  have exactUpper : ((minor310Cell6Weight7Data.range (RatInterval.point (34373/150000:ℚ)) (RatInterval.point (34373/150000:ℚ)) (RatInterval.point (97/50:ℚ))).hi:ℝ)≤
      (((11203357/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight8First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(12973/150000 : ℝ)^p) (34373/150000 : ℝ) := by
  let v0 : ℝ := (12973/150000 : ℝ)
  have h0 : (⟨(12973/150000:ℚ), (12973/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12973/150000:ℚ)
  let v2 : ℝ := (34373/150000 : ℝ)
  have h2 : (⟨(34373/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34373/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(79267033299033/10000000000000:ℚ), (95890738934211/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) (right:=powerIntervalFromScaled (103/50:ℚ) (95613935978387,95890738934211)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(4729083359/10000000000000:ℚ), (4775613519/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12973/150000:ℚ) (4729083359,4775613519)) (right:=powerIntervalFromScaled (12973/150000:ℚ) (4729083359,4775613519)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(9908970297799/1250000000000:ℚ), (9589551454773/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5568841307363/625000000000:ℚ), (1352126755123/125000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(99649399957/10000000000000:ℚ), (2505960331/250000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) (right:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(205477062711/5000000000000:ℚ), (82756833971/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(88687676747953/10000000000000:ℚ), (53879593142209/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (88687676747953/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight8Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((34373/150000 : ℝ)^p+(12973/150000 : ℝ)^p) (97/50 : ℝ)≤0 := by
  let v0 : ℝ := (34373/150000 : ℝ)
  have h0 : (⟨(34373/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (34373/150000:ℚ)
  let v2 : ℝ := (12973/150000 : ℝ)
  have h2 : (⟨(12973/150000:ℚ), (12973/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (12973/150000:ℚ)
  let v4 : ℝ := (97/50 : ℝ)
  have h4 : (⟨(97/50:ℚ), (97/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (97/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(99649399957/10000000000000:ℚ), (2505960331/250000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) (right:=powerIntervalFromScaled (34373/150000:ℚ) (99649399957,100238413240)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(4729083359/10000000000000:ℚ), (4775613519/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (12973/150000:ℚ) (4729083359,4775613519)) (right:=powerIntervalFromScaled (12973/150000:ℚ) (4729083359,4775613519)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(26094620829/2500000000000:ℚ), (105014026759/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(117321415247/10000000000000:ℚ), (23691164437/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(79267033299033/10000000000000:ℚ), (4967339329257/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) (right:=powerIntervalFromScaled (97/50:ℚ) (79267033299033,79477429268112)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(81724311331303/2500000000000:ℚ), (328082828018767/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-128111526017/3906250000:ℚ), (-326778789503027/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-326778789503027/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight8Data : MinorBoxPowers := ⟨⟨(99649399957,100238413240),(99649399957,100238413240)⟩,⟨(79267033299033,79477429268112),(79267033299033,79477429268112)⟩,⟨(4729083359,4775613519),(4729083359,4775613519)⟩,⟨(4007399884015,4020415786780),(4007399884015,4020415786780)⟩,⟨(324596282455655,324871645713905),(326047397344698,326324346301539)⟩⟩

private theorem minor310Cell6Weight8 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(12973/150000 : ℝ)^p) : minorWeight p x y z≤(1548237/125000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(12973/150000:ℚ), (34373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(97/50:ℚ), (103/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(12973/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight8First p hp y hy)
  have boundY : minorWeight p (34373/150000 : ℝ) y (12973/150000 : ℝ)≤minorWeight p (34373/150000 : ℝ) (97/50 : ℝ) (12973/150000 : ℝ) := by
    rw [minorWeight_swap p (34373/150000 : ℝ) y,minorWeight_swap p (34373/150000 : ℝ) (97/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(97/50 : ℝ)) (by norm_num : 0≤(34373/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight8Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight8Data) (by decide +kernel) hp
    (RatInterval.point_contains (34373/150000:ℚ)) (RatInterval.point_contains (97/50:ℚ)) (RatInterval.point_contains (12973/150000:ℚ))
  have exactUpper : ((minor310Cell6Weight8Data.range (RatInterval.point (34373/150000:ℚ)) (RatInterval.point (97/50:ℚ)) (RatInterval.point (12973/150000:ℚ))).hi:ℝ)≤
      (((1548237/125000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight9Corner0 : MinorBoxPowers := ⟨⟨(11872746629412,11875356495483),(11872746629412,11875356495483)⟩,⟨(11872746629412,11875356495483),(11872746629412,11875356495483)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(11314785309804,11319760286671),(11314785309804,11319760286671)⟩,⟨(121811500332266,121885723730985),(121923167684087,121997486363947)⟩⟩
private theorem minor310Cell6Weight9Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (789320483/10000000000 : ℝ)≤minorWeight p (158473/150000 : ℝ) (158473/150000 : ℝ) (188873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight9Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (158473/150000:ℚ))
    (RatInterval.point_contains (158473/150000:ℚ)) (RatInterval.point_contains (188873/150000:ℚ))
  have h0 : (((789320483/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight9Corner0.range
    (RatInterval.point (158473/150000:ℚ)) (RatInterval.point (158473/150000:ℚ))
    (RatInterval.point (188873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight9Corner1 : MinorBoxPowers := ⟨⟨(11872746629412,11875356495483),(11872746629412,11875356495483)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(13781977206099,13797719059316),(13781977206099,13797719059316)⟩,⟨(164481622616421,164593890661387),(164692978004063,164805441879991)⟩⟩
private theorem minor310Cell6Weight9Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (789320483/10000000000 : ℝ)≤minorWeight p (158473/150000 : ℝ) (188873/150000 : ℝ) (188873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight9Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (158473/150000:ℚ))
    (RatInterval.point_contains (188873/150000:ℚ)) (RatInterval.point_contains (188873/150000:ℚ))
  have h0 : (((789320483/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight9Corner1.range
    (RatInterval.point (158473/150000:ℚ)) (RatInterval.point (188873/150000:ℚ))
    (RatInterval.point (188873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight9Corner2 : MinorBoxPowers := ⟨⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(11872746629412,11875356495483),(11872746629412,11875356495483)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(13781977206099,13797719059316),(13781977206099,13797719059316)⟩,⟨(164481622616421,164593890661387),(164692978004063,164805441879991)⟩⟩
private theorem minor310Cell6Weight9Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (789320483/10000000000 : ℝ)≤minorWeight p (188873/150000 : ℝ) (158473/150000 : ℝ) (188873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight9Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (188873/150000:ℚ))
    (RatInterval.point_contains (158473/150000:ℚ)) (RatInterval.point_contains (188873/150000:ℚ))
  have h0 : (((789320483/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight9Corner2.range
    (RatInterval.point (188873/150000:ℚ)) (RatInterval.point (158473/150000:ℚ))
    (RatInterval.point (188873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight9Corner3 : MinorBoxPowers := ⟨⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(20542136341226,20561079952186),(20542136341226,20561079952186)⟩,⟨(16787140940699,16818116852173),(16787140940699,16818116852173)⟩,⟨(212191230015180,212349240497518),(212520054012625,212678389603124)⟩⟩
private theorem minor310Cell6Weight9Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (789320483/10000000000 : ℝ)≤minorWeight p (188873/150000 : ℝ) (188873/150000 : ℝ) (188873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight9Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (188873/150000:ℚ))
    (RatInterval.point_contains (188873/150000:ℚ)) (RatInterval.point_contains (188873/150000:ℚ))
  have h0 : (((789320483/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight9Corner3.range
    (RatInterval.point (188873/150000:ℚ)) (RatInterval.point (188873/150000:ℚ))
    (RatInterval.point (188873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight9 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(158473/150000:ℚ), (188873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(158473/150000:ℚ), (188873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(158473/150000:ℚ), (188873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (789320483/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(158473/150000:ℚ), (188873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight9Corner0Sound p hp) (minor310Cell6Weight9Corner1Sound p hp) (minor310Cell6Weight9Corner2Sound p hp) (minor310Cell6Weight9Corner3Sound p hp)


private def minor310Cell6Weight10Corner0 : MinorBoxPowers := ⟨⟨(4674471353257,4679019332351),(4674471353257,4679019332351)⟩,⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(7216801870118,7225153959330),(7216801870118,7225153959330)⟩,⟨(46009927857470,46027042337140),(46035364913526,46052495057339)⟩⟩
private theorem minor310Cell6Weight10Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1448020141/10000000000 : ℝ)≤minorWeight p (39209/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight10Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (39209/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1448020141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight10Corner0.range
    (RatInterval.point (39209/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight10Corner1 : MinorBoxPowers := ⟨⟨(4674471353257,4679019332351),(4674471353257,4679019332351)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(7988480047855,7994844601251),(7988480047855,7994844601251)⟩,⟨(55116554206687,55139482460107),(55145346464131,55168293715527)⟩⟩
private theorem minor310Cell6Weight10Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1448020141/10000000000 : ℝ)≤minorWeight p (39209/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight10Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (39209/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1448020141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight10Corner1.range
    (RatInterval.point (39209/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight10Corner2 : MinorBoxPowers := ⟨⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(8431936375288,8437037703846),(8431936375288,8437037703846)⟩,⟨(54137692466964,54159977033103),(54159801088905,54182100146055)⟩⟩
private theorem minor310Cell6Weight10Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1448020141/10000000000 : ℝ)≤minorWeight p (45009/50000 : ℝ) (191/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight10Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (45009/50000:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1448020141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight10Corner2.range
    (RatInterval.point (45009/50000:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight10Corner3 : MinorBoxPowers := ⟨⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(9333546453267,9335829480843),(9333546453267,9335829480843)⟩,⟨(63831428854136,63860266664938),(63856575313230,63885430616094)⟩⟩
private theorem minor310Cell6Weight10Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1448020141/10000000000 : ℝ)≤minorWeight p (45009/50000 : ℝ) (209/200 : ℝ) (209/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight10Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (45009/50000:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (209/200:ℚ))
  have h0 : (((1448020141/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight10Corner3.range
    (RatInterval.point (45009/50000:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (209/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight10 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(39209/50000:ℚ), (45009/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1448020141/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight10Corner0Sound p hp) (minor310Cell6Weight10Corner1Sound p hp) (minor310Cell6Weight10Corner2Sound p hp) (minor310Cell6Weight10Corner3Sound p hp)


private def minor310Cell6Weight11Corner0 : MinorBoxPowers := ⟨⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(9013378447235,9016699150337),(9013378447235,9016699150337)⟩,⟨(45100434307505,45116990988481),(45119652418137,45136220839780)⟩⟩
private theorem minor310Cell6Weight11Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (43202771/250000000 : ℝ)≤minorWeight p (191/200 : ℝ) (191/200 : ℝ) (45009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight11Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45009/50000:ℚ))
  have h0 : (((43202771/250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight11Corner0.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight11Corner1 : MinorBoxPowers := ⟨⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(9977160962066,9977241859336),(9977160962066,9977241859336)⟩,⟨(54137692466964,54159977033103),(54159801088905,54182100146055)⟩⟩
private theorem minor310Cell6Weight11Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (43202771/250000000 : ℝ)≤minorWeight p (191/200 : ℝ) (209/200 : ℝ) (45009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight11Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (191/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45009/50000:ℚ))
  have h0 : (((43202771/250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight11Corner1.range
    (RatInterval.point (191/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight11Corner2 : MinorBoxPowers := ⟨⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(8658657204732,8660252066318),(8658657204732,8660252066318)⟩,⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(9977160962066,9977241859336),(9977160962066,9977241859336)⟩,⟨(54137692466964,54159977033103),(54159801088905,54182100146055)⟩⟩
private theorem minor310Cell6Weight11Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (43202771/250000000 : ℝ)≤minorWeight p (209/200 : ℝ) (191/200 : ℝ) (45009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight11Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (191/200:ℚ)) (RatInterval.point_contains (45009/50000:ℚ))
  have h0 : (((43202771/250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight11Corner2.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (191/200:ℚ))
    (RatInterval.point (45009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight11Corner3 : MinorBoxPowers := ⟨⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(11474117458290,11476137855804),(11474117458290,11476137855804)⟩,⟨(7196846453203,7199874386912),(7196846453203,7199874386912)⟩,⟨(11040110517156,11043998811959),(11040110517156,11043998811959)⟩,⟨(63831428854136,63860266664938),(63856575313230,63885430616094)⟩⟩
private theorem minor310Cell6Weight11Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (43202771/250000000 : ℝ)≤minorWeight p (209/200 : ℝ) (209/200 : ℝ) (45009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight11Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209/200:ℚ))
    (RatInterval.point_contains (209/200:ℚ)) (RatInterval.point_contains (45009/50000:ℚ))
  have h0 : (((43202771/250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight11Corner3.range
    (RatInterval.point (209/200:ℚ)) (RatInterval.point (209/200:ℚ))
    (RatInterval.point (45009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight11 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/200:ℚ), (209/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(39209/50000:ℚ), (45009/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (43202771/250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(39209/50000:ℚ), (45009/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight11Corner0Sound p hp) (minor310Cell6Weight11Corner1Sound p hp) (minor310Cell6Weight11Corner2Sound p hp) (minor310Cell6Weight11Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell6Weight12First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(191/100 : ℝ)^p) (13041/50000 : ℝ) := by
  let v0 : ℝ := (191/100 : ℝ)
  have h0 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v2 : ℝ := (13041/50000 : ℝ)
  have h2 : (⟨(13041/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13041/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(1136060053/10000000000000:ℚ), (37548185161/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2741/50000:ℚ) (1136060053,1149332094)) (right:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(75500223852541/10000000000000:ℚ), (15139180550143/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) (right:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37750679956297/5000000000000:ℚ), (75846095491359/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16972705708351/2000000000000:ℚ), (85554395714253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(18673439491/1250000000000:ℚ), (37548185161/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) (right:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(616074115687/10000000000000:ℚ), (619995633379/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10530441613547/1250000000000:ℚ), (42469160799283/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10530441613547/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight12Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((13041/50000 : ℝ)^p+(191/100 : ℝ)^p) (13041/50000 : ℝ) := by
  let v0 : ℝ := (13041/50000 : ℝ)
  have h0 : (⟨(13041/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13041/50000:ℚ)
  let v2 : ℝ := (191/100 : ℝ)
  have h2 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(18673439491/1250000000000:ℚ), (37548185161/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) (right:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(75500223852541/10000000000000:ℚ), (15139180550143/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) (right:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(75649611368469/10000000000000:ℚ), (75846095491359/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(85030163178159/10000000000000:ℚ), (85554395714253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(616074115687/10000000000000:ℚ), (619995633379/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(4220508377239/500000000000:ℚ), (42469160799283/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (4220508377239/500000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight12Data : MinorBoxPowers := ⟨⟨(149387515928,150192740644),(149387515928,150192740644)⟩,⟨(149387515928,150192740644),(149387515928,150192740644)⟩,⟨(75500223852541,75695902750715),(75500223852541,75695902750715)⟩,⟨(482242019264,487454767157),(482242019264,487454767157)⟩,⟨(300430847397865,300680042236388),(301745622543926,301996229269303)⟩⟩

private theorem minor310Cell6Weight12 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p) : minorWeight p x y z≤(16225191/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(191/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight12First p hp y hy)
  have boundY : minorWeight p (13041/50000 : ℝ) y (191/100 : ℝ)≤minorWeight p (13041/50000 : ℝ) (13041/50000 : ℝ) (191/100 : ℝ) := by
    rw [minorWeight_swap p (13041/50000 : ℝ) y,minorWeight_swap p (13041/50000 : ℝ) (13041/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(13041/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight12Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight12Data) (by decide +kernel) hp
    (RatInterval.point_contains (13041/50000:ℚ)) (RatInterval.point_contains (13041/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ))
  have exactUpper : ((minor310Cell6Weight12Data.range (RatInterval.point (13041/50000:ℚ)) (RatInterval.point (13041/50000:ℚ)) (RatInterval.point (191/100:ℚ))).hi:ℝ)≤
      (((16225191/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight13First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(2741/50000 : ℝ)^p) (13041/50000 : ℝ) := by
  let v0 : ℝ := (2741/50000 : ℝ)
  have h0 : (⟨(2741/50000:ℚ), (2741/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2741/50000:ℚ)
  let v2 : ℝ := (13041/50000 : ℝ)
  have h2 : (⟨(13041/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13041/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(75500223852541/10000000000000:ℚ), (50163471918701/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) (right:=powerIntervalFromScaled (209/100:ℚ) (100031549887652,100326943837402)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1136060053/10000000000000:ℚ), (574666047/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2741/50000:ℚ) (1136060053,1149332094)) (right:=powerIntervalFromScaled (2741/50000:ℚ) (1136060053,1149332094)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(37750679956297/5000000000000:ℚ), (12541011646187/1250000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16972705708351/2000000000000:ℚ), (14146261136899/1250000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(18673439491/1250000000000:ℚ), (37548185161/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) (right:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(616074115687/10000000000000:ℚ), (619995633379/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(10530441613547/1250000000000:ℚ), (22510802995901/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (10530441613547/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight13Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((13041/50000 : ℝ)^p+(2741/50000 : ℝ)^p) (191/100 : ℝ)≤0 := by
  let v0 : ℝ := (13041/50000 : ℝ)
  have h0 : (⟨(13041/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13041/50000:ℚ)
  let v2 : ℝ := (2741/50000 : ℝ)
  have h2 : (⟨(2741/50000:ℚ), (2741/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2741/50000:ℚ)
  let v4 : ℝ := (191/100 : ℝ)
  have h4 : (⟨(191/100:ℚ), (191/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (191/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(18673439491/1250000000000:ℚ), (37548185161/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) (right:=powerIntervalFromScaled (13041/50000:ℚ) (149387515928,150192740644)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(1136060053/10000000000000:ℚ), (574666047/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2741/50000:ℚ) (1136060053,1149332094)) (right:=powerIntervalFromScaled (2741/50000:ℚ) (1136060053,1149332094)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(150523575981/10000000000000:ℚ), (75671036369/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(84594249701/5000000000000:ℚ), (170713858049/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(75500223852541/10000000000000:ℚ), (15139180550143/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) (right:=powerIntervalFromScaled (191/100:ℚ) (75500223852541,75695902750715)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(311362923167879/10000000000000:ℚ), (39059085819369/1250000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-6246069961111/200000000000:ℚ), (-31119220930983/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-31119220930983/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight13Data : MinorBoxPowers := ⟨⟨(149387515928,150192740644),(149387515928,150192740644)⟩,⟨(75500223852541,75695902750715),(75500223852541,75695902750715)⟩,⟨(1136060053,1149332094),(1136060053,1149332094)⟩,⟨(4556571220656,4569289404619),(4556571220656,4569289404619)⟩,⟨(299444400055106,299692536506699),(300752153203495,301001692950708)⟩⟩

private theorem minor310Cell6Weight13 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(2741/50000 : ℝ)^p) : minorWeight p x y z≤(19074031/1250000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(2741/50000:ℚ), (13041/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(191/100:ℚ), (209/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(2741/50000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight13First p hp y hy)
  have boundY : minorWeight p (13041/50000 : ℝ) y (2741/50000 : ℝ)≤minorWeight p (13041/50000 : ℝ) (191/100 : ℝ) (2741/50000 : ℝ) := by
    rw [minorWeight_swap p (13041/50000 : ℝ) y,minorWeight_swap p (13041/50000 : ℝ) (191/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(191/100 : ℝ)) (by norm_num : 0≤(13041/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight13Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight13Data) (by decide +kernel) hp
    (RatInterval.point_contains (13041/50000:ℚ)) (RatInterval.point_contains (191/100:ℚ)) (RatInterval.point_contains (2741/50000:ℚ))
  have exactUpper : ((minor310Cell6Weight13Data.range (RatInterval.point (13041/50000:ℚ)) (RatInterval.point (191/100:ℚ)) (RatInterval.point (2741/50000:ℚ))).hi:ℝ)≤
      (((19074031/1250000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight14Corner0 : MinorBoxPowers := ⟨⟨(10309987900785,10310390909478),(10309987900785,10310390909478)⟩,⟨(10309987900785,10310390909478),(10309987900785,10310390909478)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(10222107403508,10222906566161),(10222107403508,10222906566161)⟩,⟨(118813107188617,118884781591773),(118929240133536,119001012923129)⟩⟩
private theorem minor310Cell6Weight14Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (88434731/1250000000 : ℝ)≤minorWeight p (50491/50000 : ℝ) (50491/50000 : ℝ) (65291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight14Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (50491/50000:ℚ))
    (RatInterval.point_contains (50491/50000:ℚ)) (RatInterval.point_contains (65291/50000:ℚ))
  have h0 : (((88434731/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight14Corner0.range
    (RatInterval.point (50491/50000:ℚ)) (RatInterval.point (50491/50000:ℚ))
    (RatInterval.point (65291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight14Corner1 : MinorBoxPowers := ⟨⟨(10309987900785,10310390909478),(10309987900785,10310390909478)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(13646556168064,13661663253367),(13646556168064,13661663253367)⟩,⟨(182518502447444,182647712545460),(182788288665365,182917755586358)⟩⟩
private theorem minor310Cell6Weight14Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (88434731/1250000000 : ℝ)≤minorWeight p (50491/50000 : ℝ) (65291/50000 : ℝ) (65291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight14Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (50491/50000:ℚ))
    (RatInterval.point_contains (65291/50000:ℚ)) (RatInterval.point_contains (65291/50000:ℚ))
  have h0 : (((88434731/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight14Corner1.range
    (RatInterval.point (50491/50000:ℚ)) (RatInterval.point (65291/50000:ℚ))
    (RatInterval.point (65291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight14Corner2 : MinorBoxPowers := ⟨⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(10309987900785,10310390909478),(10309987900785,10310390909478)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(13646556168064,13661663253367),(13646556168064,13661663253367)⟩,⟨(182518502447444,182647712545460),(182788288665365,182917755586358)⟩⟩
private theorem minor310Cell6Weight14Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (88434731/1250000000 : ℝ)≤minorWeight p (65291/50000 : ℝ) (50491/50000 : ℝ) (65291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight14Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (65291/50000:ℚ))
    (RatInterval.point_contains (50491/50000:ℚ)) (RatInterval.point_contains (65291/50000:ℚ))
  have h0 : (((88434731/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight14Corner2.range
    (RatInterval.point (65291/50000:ℚ)) (RatInterval.point (50491/50000:ℚ))
    (RatInterval.point (65291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight14Corner3 : MinorBoxPowers := ⟨⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(23015450449927,23040028524665),(23015450449927,23040028524665)⟩,⟨(18218209601695,18257140632215),(18218209601695,18257140632215)⟩,⟨(256844622489840,257047846468038),(257305557053156,257509258242992)⟩⟩
private theorem minor310Cell6Weight14Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (88434731/1250000000 : ℝ)≤minorWeight p (65291/50000 : ℝ) (65291/50000 : ℝ) (65291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight14Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (65291/50000:ℚ))
    (RatInterval.point_contains (65291/50000:ℚ)) (RatInterval.point_contains (65291/50000:ℚ))
  have h0 : (((88434731/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight14Corner3.range
    (RatInterval.point (65291/50000:ℚ)) (RatInterval.point (65291/50000:ℚ))
    (RatInterval.point (65291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight14 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(50491/50000:ℚ), (65291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(50491/50000:ℚ), (65291/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(50491/50000:ℚ), (65291/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (88434731/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(50491/50000:ℚ), (65291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight14Corner0Sound p hp) (minor310Cell6Weight14Corner1Sound p hp) (minor310Cell6Weight14Corner2Sound p hp) (minor310Cell6Weight14Corner3Sound p hp)


private def minor310Cell6Weight15Corner0 : MinorBoxPowers := ⟨⟨(4370677732252,4375306096446),(4370677732252,4375306096446)⟩,⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(6919347571858,6928389445780),(6919347571858,6928389445780)⟩,⟨(45389350607559,45406084002506),(45418681470056,45435432830173)⟩⟩
private theorem minor310Cell6Weight15Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (686827419/5000000000 : ℝ)≤minorWeight p (115127/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight15Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (115127/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((686827419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight15Corner0.range
    (RatInterval.point (115127/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight15Corner1 : MinorBoxPowers := ⟨⟨(4370677732252,4375306096446),(4370677732252,4375306096446)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(7923589060787,7930131273112),(7923589060787,7930131273112)⟩,⟨(57623026434075,57647622062157),(57657914034698,57682533061304)⟩⟩
private theorem minor310Cell6Weight15Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (686827419/5000000000 : ℝ)≤minorWeight p (115127/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight15Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (115127/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((686827419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight15Corner1.range
    (RatInterval.point (115127/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight15Corner2 : MinorBoxPowers := ⟨⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(8455881889321,8460912620290),(8455881889321,8460912620290)⟩,⟨(55910089467091,55933542654040),(55935321410873,55958791334326)⟩⟩
private theorem minor310Cell6Weight15Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (686827419/5000000000 : ℝ)≤minorWeight p (137527/150000 : ℝ) (47/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight15Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (137527/150000:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((686827419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight15Corner2.range
    (RatInterval.point (137527/150000:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight15Corner3 : MinorBoxPowers := ⟨⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(9683128725899,9684234452222),(9683128725899,9684234452222)⟩,⟨(69146247971384,69178835069408),(69176526122215,69209134872587)⟩⟩
private theorem minor310Cell6Weight15Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (686827419/5000000000 : ℝ)≤minorWeight p (137527/150000 : ℝ) (53/50 : ℝ) (53/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight15Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (137527/150000:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (53/50:ℚ))
  have h0 : (((686827419/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight15Corner3.range
    (RatInterval.point (137527/150000:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (53/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight15 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(115127/150000:ℚ), (137527/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (686827419/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight15Corner0Sound p hp) (minor310Cell6Weight15Corner1Sound p hp) (minor310Cell6Weight15Corner2Sound p hp) (minor310Cell6Weight15Corner3Sound p hp)


private def minor310Cell6Weight16Corner0 : MinorBoxPowers := ⟨⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(8697139532293,8701445710152),(8697139532293,8701445710152)⟩,⟨(43835571608546,43851359994867),(43856125404068,43871926204602)⟩⟩
private theorem minor310Cell6Weight16Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1647115919/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (47/50 : ℝ) (137527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight16Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (137527/150000:ℚ))
  have h0 : (((1647115919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight16Corner0.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (137527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight16Corner1 : MinorBoxPowers := ⟨⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(9959401365888,9959545041076),(9959401365888,9959545041076)⟩,⟨(55910089467091,55933542654040),(55935321410873,55958791334326)⟩⟩
private theorem minor310Cell6Weight16Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1647115919/10000000000 : ℝ)≤minorWeight p (47/50 : ℝ) (53/50 : ℝ) (137527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight16Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (47/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (137527/150000:ℚ))
  have h0 : (((1647115919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight16Corner1.range
    (RatInterval.point (47/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (137527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight16Corner2 : MinorBoxPowers := ⟨⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(8240317132739,8242356876949),(8240317132739,8242356876949)⟩,⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(9959401365888,9959545041076),(9959401365888,9959545041076)⟩,⟨(55910089467091,55933542654040),(55935321410873,55958791334326)⟩⟩
private theorem minor310Cell6Weight16Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1647115919/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (47/50 : ℝ) (137527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight16Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (47/50:ℚ)) (RatInterval.point_contains (137527/150000:ℚ))
  have h0 : (((1647115919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight16Corner2.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (47/50:ℚ))
    (RatInterval.point (137527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight16Corner3 : MinorBoxPowers := ⟨⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(11996526648993,11999323072909),(11996526648993,11999323072909)⟩,⟨(7621915155991,7624562402861),(7621915155991,7624562402861)⟩,⟨(11399546779850,11404861931741),(11399546779850,11404861931741)⟩,⟨(69146247971384,69178835069408),(69176526122215,69209134872587)⟩⟩
private theorem minor310Cell6Weight16Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1647115919/10000000000 : ℝ)≤minorWeight p (53/50 : ℝ) (53/50 : ℝ) (137527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight16Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (53/50:ℚ))
    (RatInterval.point_contains (53/50:ℚ)) (RatInterval.point_contains (137527/150000:ℚ))
  have h0 : (((1647115919/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight16Corner3.range
    (RatInterval.point (53/50:ℚ)) (RatInterval.point (53/50:ℚ))
    (RatInterval.point (137527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight16 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/50:ℚ), (53/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(115127/150000:ℚ), (137527/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1647115919/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(115127/150000:ℚ), (137527/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight16Corner0Sound p hp) (minor310Cell6Weight16Corner1Sound p hp) (minor310Cell6Weight16Corner2Sound p hp) (minor310Cell6Weight16Corner3Sound p hp)


private theorem minor310Cell6Weight17First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(47/25 : ℝ)^p) (43873/150000 : ℝ) := by
  let v0 : ℝ := (47/25 : ℝ)
  have h0 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v2 : ℝ := (43873/150000 : ℝ)
  have h2 : (⟨(43873/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43873/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(19162453/2500000000000:ℚ), (214840113067/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3473/150000:ℚ) (76649812,77813089)) (right:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(71857006530157/10000000000000:ℚ), (72038681006331/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) (right:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71857083179969/10000000000000:ℚ), (36126760559699/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16153472298857/2000000000000:ℚ), (81501971822681/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53446565837/2500000000000:ℚ), (214840113067/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) (right:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(881654550047/10000000000000:ℚ), (886859986741/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9985062688443/1250000000000:ℚ), (40310158636317/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9985062688443/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight17Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((43873/150000 : ℝ)^p+(47/25 : ℝ)^p) (43873/150000 : ℝ) := by
  let v0 : ℝ := (43873/150000 : ℝ)
  have h0 : (⟨(43873/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43873/150000:ℚ)
  let v2 : ℝ := (47/25 : ℝ)
  have h2 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(53446565837/2500000000000:ℚ), (214840113067/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) (right:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(71857006530157/10000000000000:ℚ), (72038681006331/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) (right:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(14414158558701/2000000000000:ℚ), (36126760559699/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(81007571099899/10000000000000:ℚ), (81501971822681/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(881654550047/10000000000000:ℚ), (886859986741/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(40060355556579/5000000000000:ℚ), (40310158636317/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (40060355556579/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight17Data : MinorBoxPowers := ⟨⟨(213786263348,214840113067),(213786263348,214840113067)⟩,⟨(213786263348,214840113067),(213786263348,214840113067)⟩,⟨(71857006530157,72038681006331),(71857006530157,72038681006331)⟩,⟨(624504109901,630676214585),(624504109901,630676214585)⟩,⟨(277401438050978,277626135787033),(278587273268623,278813221344333)⟩⟩

private theorem minor310Cell6Weight17 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p) : minorWeight p x y z≤(11367573/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(47/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight17First p hp y hy)
  have boundY : minorWeight p (43873/150000 : ℝ) y (47/25 : ℝ)≤minorWeight p (43873/150000 : ℝ) (43873/150000 : ℝ) (47/25 : ℝ) := by
    rw [minorWeight_swap p (43873/150000 : ℝ) y,minorWeight_swap p (43873/150000 : ℝ) (43873/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(43873/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight17Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight17Data) (by decide +kernel) hp
    (RatInterval.point_contains (43873/150000:ℚ)) (RatInterval.point_contains (43873/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ))
  have exactUpper : ((minor310Cell6Weight17Data.range (RatInterval.point (43873/150000:ℚ)) (RatInterval.point (43873/150000:ℚ)) (RatInterval.point (47/25:ℚ))).hi:ℝ)≤
      (((11367573/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight18First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(3473/150000 : ℝ)^p) (43873/150000 : ℝ) := by
  let v0 : ℝ := (3473/150000 : ℝ)
  have h0 : (⟨(3473/150000:ℚ), (3473/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3473/150000:ℚ)
  let v2 : ℝ := (43873/150000 : ℝ)
  have h2 : (⟨(43873/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43873/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(71857006530157/10000000000000:ℚ), (52450372553417/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) (right:=powerIntervalFromScaled (53/25:ℚ) (104585922039723,104900745106834)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(19162453/2500000000000:ℚ), (77813089/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3473/150000:ℚ) (76649812,77813089)) (right:=powerIntervalFromScaled (3473/150000:ℚ) (76649812,77813089)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(71857083179969/10000000000000:ℚ), (104900822919923/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16153472298857/2000000000000:ℚ), (59164064126837/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(53446565837/2500000000000:ℚ), (214840113067/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) (right:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(881654550047/10000000000000:ℚ), (886859986741/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(9985062688443/1250000000000:ℚ), (117446473703627/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (9985062688443/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight18Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((43873/150000 : ℝ)^p+(3473/150000 : ℝ)^p) (47/25 : ℝ)≤0 := by
  let v0 : ℝ := (43873/150000 : ℝ)
  have h0 : (⟨(43873/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (43873/150000:ℚ)
  let v2 : ℝ := (3473/150000 : ℝ)
  have h2 : (⟨(3473/150000:ℚ), (3473/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3473/150000:ℚ)
  let v4 : ℝ := (47/25 : ℝ)
  have h4 : (⟨(47/25:ℚ), (47/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (47/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(53446565837/2500000000000:ℚ), (214840113067/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) (right:=powerIntervalFromScaled (43873/150000:ℚ) (213786263348,214840113067)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(19162453/2500000000000:ℚ), (77813089/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3473/150000:ℚ) (76649812,77813089)) (right:=powerIntervalFromScaled (3473/150000:ℚ) (76649812,77813089)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(5346572829/250000000000:ℚ), (53729481539/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(240381914391/10000000000000:ℚ), (7575856897/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(71857006530157/10000000000000:ℚ), (72038681006331/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) (right:=powerIntervalFromScaled (47/25:ℚ) (71857006530157,72038681006331)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(296338294930367/10000000000000:ℚ), (59475135038827/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-580342369687/19531250000:ℚ), (-296095867509663/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-296095867509663/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight18Data : MinorBoxPowers := ⟨⟨(213786263348,214840113067),(213786263348,214840113067)⟩,⟨(71857006530157,72038681006331),(71857006530157,72038681006331)⟩,⟨(76649812,77813089),(76649812,77813089)⟩,⟨(5093516347931,5105715938010),(5093516347931,5105715938010)⟩,⟨(276025074818473,276248322873770),(277201743724224,277426231024926)⟩⟩

private theorem minor310Cell6Weight18 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(3473/150000 : ℝ)^p) : minorWeight p x y z≤(184972903/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(3473/150000:ℚ), (43873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(47/25:ℚ), (53/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(3473/150000 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight18First p hp y hy)
  have boundY : minorWeight p (43873/150000 : ℝ) y (3473/150000 : ℝ)≤minorWeight p (43873/150000 : ℝ) (47/25 : ℝ) (3473/150000 : ℝ) := by
    rw [minorWeight_swap p (43873/150000 : ℝ) y,minorWeight_swap p (43873/150000 : ℝ) (47/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(47/25 : ℝ)) (by norm_num : 0≤(43873/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight18Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight18Data) (by decide +kernel) hp
    (RatInterval.point_contains (43873/150000:ℚ)) (RatInterval.point_contains (47/25:ℚ)) (RatInterval.point_contains (3473/150000:ℚ))
  have exactUpper : ((minor310Cell6Weight18Data.range (RatInterval.point (43873/150000:ℚ)) (RatInterval.point (47/25:ℚ)) (RatInterval.point (3473/150000:ℚ))).hi:ℝ)≤
      (((184972903/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight19Corner0 : MinorBoxPowers := ⟨⟨(8891997077942,8893332494935),(8891997077942,8893332494935)⟩,⟨(8891997077942,8893332494935),(8891997077942,8893332494935)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(9187913431117,9190673354887),(9187913431117,9190673354887)⟩,⟨(118047389903445,118118416294382),(118201220993959,118272377472294)⟩⟩
private theorem minor310Cell6Weight19Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (636563627/10000000000 : ℝ)≤minorWeight p (144473/150000 : ℝ) (144473/150000 : ℝ) (202873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight19Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (144473/150000:ℚ))
    (RatInterval.point_contains (144473/150000:ℚ)) (RatInterval.point_contains (202873/150000:ℚ))
  have h0 : (((636563627/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight19Corner0.range
    (RatInterval.point (144473/150000:ℚ)) (RatInterval.point (144473/150000:ℚ))
    (RatInterval.point (202873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight19Corner1 : MinorBoxPowers := ⟨⟨(8891997077942,8893332494935),(8891997077942,8893332494935)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(13460684620225,13474928290504),(13460684620225,13474928290504)⟩,⟨(204345192793334,204495483209083),(204706568516327,204857212912781)⟩⟩
private theorem minor310Cell6Weight19Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (636563627/10000000000 : ℝ)≤minorWeight p (144473/150000 : ℝ) (202873/150000 : ℝ) (202873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight19Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (144473/150000:ℚ))
    (RatInterval.point_contains (202873/150000:ℚ)) (RatInterval.point_contains (202873/150000:ℚ))
  have h0 : (((636563627/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight19Corner1.range
    (RatInterval.point (144473/150000:ℚ)) (RatInterval.point (202873/150000:ℚ))
    (RatInterval.point (202873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight19Corner2 : MinorBoxPowers := ⟨⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(8891997077942,8893332494935),(8891997077942,8893332494935)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(13460684620225,13474928290504),(13460684620225,13474928290504)⟩,⟨(204345192793334,204495483209083),(204706568516327,204857212912781)⟩⟩
private theorem minor310Cell6Weight19Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (636563627/10000000000 : ℝ)≤minorWeight p (202873/150000 : ℝ) (144473/150000 : ℝ) (202873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight19Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (202873/150000:ℚ))
    (RatInterval.point_contains (144473/150000:ℚ)) (RatInterval.point_contains (202873/150000:ℚ))
  have h0 : (((636563627/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight19Corner2.range
    (RatInterval.point (202873/150000:ℚ)) (RatInterval.point (144473/150000:ℚ))
    (RatInterval.point (202873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight19Corner3 : MinorBoxPowers := ⟨⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(25683811160946,25714850281821),(25683811160946,25714850281821)⟩,⟨(19714554467205,19762233699245),(19714554467205,19762233699245)⟩,⟨(308816700823232,309074924726961),(309443909252412,309702810724324)⟩⟩
private theorem minor310Cell6Weight19Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (636563627/10000000000 : ℝ)≤minorWeight p (202873/150000 : ℝ) (202873/150000 : ℝ) (202873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight19Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (202873/150000:ℚ))
    (RatInterval.point_contains (202873/150000:ℚ)) (RatInterval.point_contains (202873/150000:ℚ))
  have h0 : (((636563627/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight19Corner3.range
    (RatInterval.point (202873/150000:ℚ)) (RatInterval.point (202873/150000:ℚ))
    (RatInterval.point (202873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight19 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(144473/150000:ℚ), (202873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(144473/150000:ℚ), (202873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(144473/150000:ℚ), (202873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (636563627/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(144473/150000:ℚ), (202873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight19Corner0Sound p hp) (minor310Cell6Weight19Corner1Sound p hp) (minor310Cell6Weight19Corner2Sound p hp) (minor310Cell6Weight19Corner3Sound p hp)


private def minor310Cell6Weight20Corner0 : MinorBoxPowers := ⟨⟨(4080602883900,4085282814876),(4080602883900,4085282814876)⟩,⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(6628720273254,6638392404297),(6628720273254,6638392404297)⟩,⟨(44906704334840,44923142774575),(44939877442013,44956336114203)⟩⟩
private theorem minor310Cell6Weight20Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (325048103/2500000000 : ℝ)≤minorWeight p (112627/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight20Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (112627/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((325048103/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight20Corner0.range
    (RatInterval.point (112627/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight20Corner1 : MinorBoxPowers := ⟨⟨(4080602883900,4085282814876),(4080602883900,4085282814876)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(7853270662930,7860003271138),(7853270662930,7860003271138)⟩,⟨(60332881455850,60359309636671),(60374377935588,60400834412797)⟩⟩
private theorem minor310Cell6Weight20Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (325048103/2500000000 : ℝ)≤minorWeight p (112627/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight20Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (112627/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((325048103/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight20Corner1.range
    (RatInterval.point (112627/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight20Corner2 : MinorBoxPowers := ⟨⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(8474299856582,8479276123448),(8474299856582,8479276123448)⟩,⟨(57864991231797,57889749247425),(57893334776949,57918111830675)⟩⟩
private theorem minor310Cell6Weight20Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (325048103/2500000000 : ℝ)≤minorWeight p (140027/150000 : ℝ) (37/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight20Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (140027/150000:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((325048103/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight20Corner2.range
    (RatInterval.point (140027/150000:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight20Corner3 : MinorBoxPowers := ⟨⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(10039650265932,10039791650452),(10039650265932,10039791650452)⟩,⟨(74816229736172,74852926415763),(74852165698061,74888888766775)⟩⟩
private theorem minor310Cell6Weight20Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (325048103/2500000000 : ℝ)≤minorWeight p (140027/150000 : ℝ) (43/40 : ℝ) (43/40 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight20Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (140027/150000:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (43/40:ℚ))
  have h0 : (((325048103/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight20Corner3.range
    (RatInterval.point (140027/150000:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (43/40:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight20 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(112627/150000:ℚ), (140027/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (325048103/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight20Corner0Sound p hp) (minor310Cell6Weight20Corner1Sound p hp) (minor310Cell6Weight20Corner2Sound p hp) (minor310Cell6Weight20Corner3Sound p hp)


private def minor310Cell6Weight21Corner0 : MinorBoxPowers := ⟨⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(8387175855729,8392408504610),(8387175855729,8392408504610)⟩,⟨(42720375739016,42735494114332),(42741867588928,42756998810084)⟩⟩
private theorem minor310Cell6Weight21Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (785522891/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (37/40 : ℝ) (140027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight21Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140027/150000:ℚ))
  have h0 : (((785522891/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight21Corner0.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight21Corner1 : MinorBoxPowers := ⟨⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(9936572879444,9936797086033),(9936572879444,9936797086033)⟩,⟨(57864991231797,57889749247425),(57893334776949,57918111830675)⟩⟩
private theorem minor310Cell6Weight21Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (785522891/5000000000 : ℝ)≤minorWeight p (37/40 : ℝ) (43/40 : ℝ) (140027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight21Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (37/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140027/150000:ℚ))
  have h0 : (((785522891/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight21Corner1.range
    (RatInterval.point (37/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight21Corner2 : MinorBoxPowers := ⟨⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(7835944295597,7838388285839),(7835944295597,7838388285839)⟩,⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(9936572879444,9936797086033),(9936572879444,9936797086033)⟩,⟨(57864991231797,57889749247425),(57893334776949,57918111830675)⟩⟩
private theorem minor310Cell6Weight21Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (785522891/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (37/40 : ℝ) (140027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight21Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (37/40:ℚ)) (RatInterval.point_contains (140027/150000:ℚ))
  have h0 : (((785522891/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight21Corner2.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (37/40:ℚ))
    (RatInterval.point (140027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight21Corner3 : MinorBoxPowers := ⟨⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(12534876006379,12538502653022),(12534876006379,12538502653022)⟩,⟨(8063749041200,8065968491384),(8063749041200,8065968491384)⟩,⟨(11765387287181,11772196301462),(11765387287181,11772196301462)⟩,⟨(74816229736172,74852926415763),(74852165698061,74888888766775)⟩⟩
private theorem minor310Cell6Weight21Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (785522891/5000000000 : ℝ)≤minorWeight p (43/40 : ℝ) (43/40 : ℝ) (140027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight21Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (43/40:ℚ))
    (RatInterval.point_contains (43/40:ℚ)) (RatInterval.point_contains (140027/150000:ℚ))
  have h0 : (((785522891/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight21Corner3.range
    (RatInterval.point (43/40:ℚ)) (RatInterval.point (43/40:ℚ))
    (RatInterval.point (140027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight21 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/40:ℚ), (43/40:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(112627/150000:ℚ), (140027/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (785522891/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(112627/150000:ℚ), (140027/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight21Corner0Sound p hp) (minor310Cell6Weight21Corner1Sound p hp) (minor310Cell6Weight21Corner2Sound p hp) (minor310Cell6Weight21Corner3Sound p hp)


private theorem minor310Cell6Weight22First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(37/20 : ℝ)^p) (48623/150000 : ℝ) := by
  let v0 : ℝ := (37/20 : ℝ)
  have h0 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v2 : ℝ := (48623/150000 : ℝ)
  have h2 : (⟨(48623/150000:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48623/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (148099823529/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(34167600763357/5000000000000:ℚ), (68503563928519/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) (right:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34167600763357/5000000000000:ℚ), (68799763575577/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38404383258013/5000000000000:ℚ), (77606133313251/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(147433964201/5000000000000:ℚ), (148099823529/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) (right:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1216035336729/10000000000000:ℚ), (76419508941/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7558605437297/1000000000000:ℚ), (38195048988261/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7558605437297/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight22Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((48623/150000 : ℝ)^p+(37/20 : ℝ)^p) (48623/150000 : ℝ) := by
  let v0 : ℝ := (48623/150000 : ℝ)
  have h0 : (⟨(48623/150000:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48623/150000:ℚ)
  let v2 : ℝ := (37/20 : ℝ)
  have h2 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(147433964201/5000000000000:ℚ), (148099823529/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) (right:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(34167600763357/5000000000000:ℚ), (68503563928519/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) (right:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(17157517363779/2500000000000:ℚ), (68799763575577/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(1542803961351/200000000000:ℚ), (77606133313251/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(1216035336729/10000000000000:ℚ), (76419508941/625000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(37958742962247/5000000000000:ℚ), (38195048988261/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (37958742962247/5000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight22Data : MinorBoxPowers := ⟨⟨(294867928402,296199647058),(294867928402,296199647058)⟩,⟨(294867928402,296199647058),(294867928402,296199647058)⟩,⟨(68335201526714,68503563928519),(68335201526714,68503563928519)⟩,⟨(787504618925,794633931416),(787504618925,794633931416)⟩,⟨(256086356718121,256288796092907),(257154724247521,257358269255975)⟩⟩

private theorem minor310Cell6Weight22 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p) : minorWeight p x y z≤(31029921/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(37/20 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight22First p hp y hy)
  have boundY : minorWeight p (48623/150000 : ℝ) y (37/20 : ℝ)≤minorWeight p (48623/150000 : ℝ) (48623/150000 : ℝ) (37/20 : ℝ) := by
    rw [minorWeight_swap p (48623/150000 : ℝ) y,minorWeight_swap p (48623/150000 : ℝ) (48623/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(48623/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight22Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight22Data) (by decide +kernel) hp
    (RatInterval.point_contains (48623/150000:ℚ)) (RatInterval.point_contains (48623/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ))
  have exactUpper : ((minor310Cell6Weight22Data.range (RatInterval.point (48623/150000:ℚ)) (RatInterval.point (48623/150000:ℚ)) (RatInterval.point (37/20:ℚ))).hi:ℝ)≤
      (((31029921/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight23First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (48623/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (48623/150000 : ℝ)
  have h2 : (⟨(48623/150000:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48623/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(34167600763357/5000000000000:ℚ), (21922874529407/2000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) (right:=powerIntervalFromScaled (43/20:ℚ) (109279260834282,109614372647035)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(34167600763357/5000000000000:ℚ), (109614372647037/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(38404383258013/5000000000000:ℚ), (61822506172929/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(147433964201/5000000000000:ℚ), (148099823529/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) (right:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(1216035336729/10000000000000:ℚ), (76419508941/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7558605437297/1000000000000:ℚ), (122428977009129/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7558605437297/1000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight23Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((48623/150000 : ℝ)^p+(0 : ℝ)^p) (37/20 : ℝ)≤0 := by
  let v0 : ℝ := (48623/150000 : ℝ)
  have h0 : (⟨(48623/150000:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (48623/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (37/20 : ℝ)
  have h4 : (⟨(37/20:ℚ), (37/20:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (37/20:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(147433964201/5000000000000:ℚ), (148099823529/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) (right:=powerIntervalFromScaled (48623/150000:ℚ) (294867928402,296199647058)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(147433964201/5000000000000:ℚ), (14809982353/500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(331431551523/10000000000000:ℚ), (83528300471/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(34167600763357/5000000000000:ℚ), (68503563928519/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) (right:=powerIntervalFromScaled (37/20:ℚ) (68335201526714,68503563928519)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(35226796387021/1250000000000:ℚ), (282782711896927/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-70612820086351/2500000000000:ℚ), (-70370064473571/2500000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-70370064473571/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight23Data : MinorBoxPowers := ⟨⟨(294867928402,296199647058),(294867928402,296199647058)⟩,⟨(68335201526714,68503563928519),(68335201526714,68503563928519)⟩,⟨(0,2),(0,2)⟩,⟨(5616894470718,5628395091482),(5616894470718,5628395091482)⟩,⟨(254248599901418,254449139961963),(255305559839714,255507191869705)⟩⟩

private theorem minor310Cell6Weight23 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(221373691/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (48623/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(37/20:ℚ), (43/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight23First p hp y hy)
  have boundY : minorWeight p (48623/150000 : ℝ) y (0 : ℝ)≤minorWeight p (48623/150000 : ℝ) (37/20 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (48623/150000 : ℝ) y,minorWeight_swap p (48623/150000 : ℝ) (37/20 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(37/20 : ℝ)) (by norm_num : 0≤(48623/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight23Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight23Data) (by decide +kernel) hp
    (RatInterval.point_contains (48623/150000:ℚ)) (RatInterval.point_contains (37/20:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight23Data.range (RatInterval.point (48623/150000:ℚ)) (RatInterval.point (37/20:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((221373691/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell6Weight24Corner0 : MinorBoxPowers := ⟨⟨(7612557755998,7615213715651),(7612557755998,7615213715651)⟩,⟨(7612557755998,7615213715651),(7612557755998,7615213715651)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(8214035904354,8219768525209),(8214035904354,8219768525209)⟩,⟨(119476001653893,119548238024447),(119676412020329,119748818465161)⟩⟩
private theorem minor310Cell6Weight24Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (572352143/10000000000 : ℝ)≤minorWeight p (137473/150000 : ℝ) (137473/150000 : ℝ) (209873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight24Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (137473/150000:ℚ))
    (RatInterval.point_contains (137473/150000:ℚ)) (RatInterval.point_contains (209873/150000:ℚ))
  have h0 : (((572352143/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight24Corner0.range
    (RatInterval.point (137473/150000:ℚ)) (RatInterval.point (137473/150000:ℚ))
    (RatInterval.point (209873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight24Corner1 : MinorBoxPowers := ⟨⟨(7612557755998,7615213715651),(7612557755998,7615213715651)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(13224595705596,13237755936456),(13224595705596,13237755936456)⟩,⟨(230405071232560,230581271727288),(230880298774636,231056978701954)⟩⟩
private theorem minor310Cell6Weight24Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (572352143/10000000000 : ℝ)≤minorWeight p (137473/150000 : ℝ) (209873/150000 : ℝ) (209873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight24Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (137473/150000:ℚ))
    (RatInterval.point_contains (209873/150000:ℚ)) (RatInterval.point_contains (209873/150000:ℚ))
  have h0 : (((572352143/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight24Corner1.range
    (RatInterval.point (137473/150000:ℚ)) (RatInterval.point (209873/150000:ℚ))
    (RatInterval.point (209873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight24Corner2 : MinorBoxPowers := ⟨⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(7612557755998,7615213715651),(7612557755998,7615213715651)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(13224595705596,13237755936456),(13224595705596,13237755936456)⟩,⟨(230405071232560,230581271727288),(230880298774636,231056978701954)⟩⟩
private theorem minor310Cell6Weight24Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (572352143/10000000000 : ℝ)≤minorWeight p (209873/150000 : ℝ) (137473/150000 : ℝ) (209873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight24Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (209873/150000:ℚ))
    (RatInterval.point_contains (137473/150000:ℚ)) (RatInterval.point_contains (209873/150000:ℚ))
  have h0 : (((572352143/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight24Corner2.range
    (RatInterval.point (209873/150000:ℚ)) (RatInterval.point (137473/150000:ℚ))
    (RatInterval.point (209873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight24Corner3 : MinorBoxPowers := ⟨⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(28555070256231,28593458893890),(28555070256231,28593458893890)⟩,⟨(21276746545860,21333992725821),(21276746545860,21333992725821)⟩,⟨(368991183676020,369315744021621),(369824896850482,370150394078405)⟩⟩
private theorem minor310Cell6Weight24Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (572352143/10000000000 : ℝ)≤minorWeight p (209873/150000 : ℝ) (209873/150000 : ℝ) (209873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight24Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (209873/150000:ℚ))
    (RatInterval.point_contains (209873/150000:ℚ)) (RatInterval.point_contains (209873/150000:ℚ))
  have h0 : (((572352143/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight24Corner3.range
    (RatInterval.point (209873/150000:ℚ)) (RatInterval.point (209873/150000:ℚ))
    (RatInterval.point (209873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight24 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(137473/150000:ℚ), (209873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(137473/150000:ℚ), (209873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(137473/150000:ℚ), (209873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (572352143/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(137473/150000:ℚ), (209873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight24Corner0Sound p hp) (minor310Cell6Weight24Corner1Sound p hp) (minor310Cell6Weight24Corner2Sound p hp) (minor310Cell6Weight24Corner3Sound p hp)


private def minor310Cell6Weight25Corner0 : MinorBoxPowers := ⟨⟨(3803911244540,3808615801627),(3803911244540,3808615801627)⟩,⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(6344888089844,6355132221908),(6344888089844,6355132221908)⟩,⟨(44559218885506,44575445751936),(44596213678133,44612463038230)⟩⟩
private theorem minor310Cell6Weight25Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (614027551/5000000000 : ℝ)≤minorWeight p (36709/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight25Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36709/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((614027551/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight25Corner0.range
    (RatInterval.point (36709/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight25Corner1 : MinorBoxPowers := ⟨⟨(3803911244540,3808615801627),(3803911244540,3808615801627)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(7777542010204,7784477172322),(7777542010204,7784477172322)⟩,⟨(63255050566890,63283488108832),(63303719552693,63332190843722)⟩⟩
private theorem minor310Cell6Weight25Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (614027551/5000000000 : ℝ)≤minorWeight p (36709/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight25Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36709/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((614027551/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight25Corner1.range
    (RatInterval.point (36709/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight25Corner2 : MinorBoxPowers := ⟨⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(8487186169175,8492124245523),(8487186169175,8492124245523)⟩,⟨(60010033341436,60036241610674),(60041484381644,60067714055524)⟩⟩
private theorem minor310Cell6Weight25Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (614027551/5000000000 : ℝ)≤minorWeight p (47509/50000 : ℝ) (91/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight25Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (47509/50000:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((614027551/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight25Corner2.range
    (RatInterval.point (47509/50000:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight25Corner3 : MinorBoxPowers := ⟨⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(10402104161718,10403563631777),(10402104161718,10403563631777)⟩,⟨(80859370474303,80900562478363),(80901525234193,80942748992755)⟩⟩
private theorem minor310Cell6Weight25Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (614027551/5000000000 : ℝ)≤minorWeight p (47509/50000 : ℝ) (109/100 : ℝ) (109/100 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight25Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (47509/50000:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (109/100:ℚ))
  have h0 : (((614027551/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight25Corner3.range
    (RatInterval.point (47509/50000:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (109/100:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight25 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36709/50000:ℚ), (47509/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (614027551/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight25Corner0Sound p hp) (minor310Cell6Weight25Corner1Sound p hp) (minor310Cell6Weight25Corner2Sound p hp) (minor310Cell6Weight25Corner3Sound p hp)


private def minor310Cell6Weight26Corner0 : MinorBoxPowers := ⟨⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(8083461628098,8089562783497),(8083461628098,8089562783497)⟩,⟨(41750180366729,41764721615078),(41772232401602,41786786707174)⟩⟩
private theorem minor310Cell6Weight26Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1499535727/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (91/100 : ℝ) (47509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight26Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47509/50000:ℚ))
  have h0 : (((1499535727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight26Corner0.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight26Corner1 : MinorBoxPowers := ⟨⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(9908679477111,9909001830853),(9908679477111,9909001830853)⟩,⟨(60010033341436,60036241610674),(60041484381644,60067714055524)⟩⟩
private theorem minor310Cell6Weight26Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1499535727/10000000000 : ℝ)≤minorWeight p (91/100 : ℝ) (109/100 : ℝ) (47509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight26Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (91/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47509/50000:ℚ))
  have h0 : (((1499535727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight26Corner1.range
    (RatInterval.point (91/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight26Corner2 : MinorBoxPowers := ⟨⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(7445287542410,7448096752765),(7445287542410,7448096752765)⟩,⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(9908679477111,9909001830853),(9908679477111,9909001830853)⟩,⟨(60010033341436,60036241610674),(60041484381644,60067714055524)⟩⟩
private theorem minor310Cell6Weight26Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1499535727/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (91/100 : ℝ) (47509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight26Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (91/100:ℚ)) (RatInterval.point_contains (47509/50000:ℚ))
  have h0 : (((1499535727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight26Corner2.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (91/100:ℚ))
    (RatInterval.point (47509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight26Corner3 : MinorBoxPowers := ⟨⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(13089419289812,13093932131581),(13089419289812,13093932131581)⟩,⟨(8522692275419,8524434622661),(8522692275419,8524434622661)⟩,⟨(12137654396371,12146025242312),(12137654396371,12146025242312)⟩,⟨(80859370474303,80900562478363),(80901525234193,80942748992755)⟩⟩
private theorem minor310Cell6Weight26Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1499535727/10000000000 : ℝ)≤minorWeight p (109/100 : ℝ) (109/100 : ℝ) (47509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight26Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (109/100:ℚ))
    (RatInterval.point_contains (109/100:ℚ)) (RatInterval.point_contains (47509/50000:ℚ))
  have h0 : (((1499535727/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight26Corner3.range
    (RatInterval.point (109/100:ℚ)) (RatInterval.point (109/100:ℚ))
    (RatInterval.point (47509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight26 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/100:ℚ), (109/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36709/50000:ℚ), (47509/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1499535727/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36709/50000:ℚ), (47509/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight26Corner0Sound p hp) (minor310Cell6Weight26Corner1Sound p hp) (minor310Cell6Weight26Corner2Sound p hp) (minor310Cell6Weight26Corner3Sound p hp)


private theorem minor310Cell6Weight27First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(91/50 : ℝ)^p) (17791/50000 : ℝ) := by
  let v0 : ℝ := (91/50 : ℝ)
  have h0 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v2 : ℝ := (17791/50000 : ℝ)
  have h2 : (⟨(17791/50000:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17791/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (19815892357/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12986526669269/2000000000000:ℚ), (16272088975107/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) (right:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12986526669269/2000000000000:ℚ), (4092792109223/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72984279881291/10000000000000:ℚ), (73866711987257/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(394683118943/10000000000000:ℚ), (19815892357/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) (right:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(40691829563/250000000000:ℚ), (818000036497/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(71348279808297/10000000000000:ℚ), (72239038804737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (71348279808297/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight27Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((17791/50000 : ℝ)^p+(91/50 : ℝ)^p) (17791/50000 : ℝ) := by
  let v0 : ℝ := (17791/50000 : ℝ)
  have h0 : (⟨(17791/50000:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17791/50000:ℚ)
  let v2 : ℝ := (91/50 : ℝ)
  have h2 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(394683118943/10000000000000:ℚ), (19815892357/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) (right:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12986526669269/2000000000000:ℚ), (16272088975107/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) (right:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(8165914558161/1250000000000:ℚ), (4092792109223/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(73427903706983/10000000000000:ℚ), (73866711987257/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(40691829563/250000000000:ℚ), (818000036497/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(71791903633989/10000000000000:ℚ), (72239038804737/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (71791903633989/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight27Data : MinorBoxPowers := ⟨⟨(394683118943,396317847140),(394683118943,396317847140)⟩,⟨(394683118943,396317847140),(394683118943,396317847140)⟩,⟨(64932633346345,65088355900428),(64932633346345,65088355900428)⟩,⟨(971797285566,979864082893),(971797285566,979864082893)⟩,⟨(236412442750465,236594721201194),(237373998757001,237557253543439)⟩⟩

private theorem minor310Cell6Weight27 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p) : minorWeight p x y z≤(4144723/1000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(91/50 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight27First p hp y hy)
  have boundY : minorWeight p (17791/50000 : ℝ) y (91/50 : ℝ)≤minorWeight p (17791/50000 : ℝ) (17791/50000 : ℝ) (91/50 : ℝ) := by
    rw [minorWeight_swap p (17791/50000 : ℝ) y,minorWeight_swap p (17791/50000 : ℝ) (17791/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(17791/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight27Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight27Data) (by decide +kernel) hp
    (RatInterval.point_contains (17791/50000:ℚ)) (RatInterval.point_contains (17791/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ))
  have exactUpper : ((minor310Cell6Weight27Data.range (RatInterval.point (17791/50000:ℚ)) (RatInterval.point (17791/50000:ℚ)) (RatInterval.point (91/50:ℚ))).hi:ℝ)≤
      (((4144723/1000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight28First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (17791/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (17791/50000 : ℝ)
  have h2 : (⟨(17791/50000:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17791/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12986526669269/2000000000000:ℚ), (57235030202757/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) (right:=powerIntervalFromScaled (109/50:ℚ) (114113778549761,114470060405514)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12986526669269/2000000000000:ℚ), (28617515101379/2500000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(72984279881291/10000000000000:ℚ), (129122228137423/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(394683118943/10000000000000:ℚ), (19815892357/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) (right:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(40691829563/250000000000:ℚ), (818000036497/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(71348279808297/10000000000000:ℚ), (127494554954903/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (71348279808297/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight28Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((17791/50000 : ℝ)^p+(0 : ℝ)^p) (91/50 : ℝ)≤0 := by
  let v0 : ℝ := (17791/50000 : ℝ)
  have h0 : (⟨(17791/50000:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17791/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (91/50 : ℝ)
  have h4 : (⟨(91/50:ℚ), (91/50:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (91/50:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(394683118943/10000000000000:ℚ), (19815892357/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) (right:=powerIntervalFromScaled (17791/50000:ℚ) (394683118943,396317847140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(394683118943/10000000000000:ℚ), (198158923571/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(443623825691/10000000000000:ℚ), (447046531577/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12986526669269/2000000000000:ℚ), (16272088975107/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) (right:=powerIntervalFromScaled (91/50:ℚ) (64932633346345,65088355900428)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(133891089960163/5000000000000:ℚ), (268684733156967/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-67060277332819/2500000000000:ℚ), (-267335133388749/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-267335133388749/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight28Data : MinorBoxPowers := ⟨⟨(394683118943,396317847140),(394683118943,396317847140)⟩,⟨(64932633346345,65088355900428),(64932633346345,65088355900428)⟩,⟨(0,2),(0,2)⟩,⟨(6125596225411,6136251616285),(6125596225411,6136251616285)⟩,⟨(234032301002204,234212166838286),(234980077680224,235160903519638)⟩⟩

private theorem minor310Cell6Weight28 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(131098391/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (17791/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(91/50:ℚ), (109/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight28First p hp y hy)
  have boundY : minorWeight p (17791/50000 : ℝ) y (0 : ℝ)≤minorWeight p (17791/50000 : ℝ) (91/50 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (17791/50000 : ℝ) y,minorWeight_swap p (17791/50000 : ℝ) (91/50 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(91/50 : ℝ)) (by norm_num : 0≤(17791/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight28Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight28Data) (by decide +kernel) hp
    (RatInterval.point_contains (17791/50000:ℚ)) (RatInterval.point_contains (91/50:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight28Data.range (RatInterval.point (17791/50000:ℚ)) (RatInterval.point (91/50:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((131098391/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight29Corner0 : MinorBoxPowers := ⟨⟨(6464502826863,6468110223611),(6464502826863,6468110223611)⟩,⟨(6464502826863,6468110223611),(6464502826863,6468110223611)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(7300501629598,7308651723932),(7300501629598,7308651723932)⟩,⟨(123101007786539,123176332983351),(123351240738420,123426780125332)⟩⟩
private theorem minor310Cell6Weight29Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (493830169/10000000000 : ℝ)≤minorWeight p (43491/50000 : ℝ) (43491/50000 : ℝ) (72291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight29Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (43491/50000:ℚ))
    (RatInterval.point_contains (43491/50000:ℚ)) (RatInterval.point_contains (72291/50000:ℚ))
  have h0 : (((493830169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight29Corner0.range
    (RatInterval.point (43491/50000:ℚ)) (RatInterval.point (43491/50000:ℚ))
    (RatInterval.point (72291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight29Corner1 : MinorBoxPowers := ⟨⟨(6464502826863,6468110223611),(6464502826863,6468110223611)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(12938592228030,12950460164888),(12938592228030,12950460164888)⟩,⟨(261186045497603,261393772158495),(261796534970511,262004896215570)⟩⟩
private theorem minor310Cell6Weight29Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (493830169/10000000000 : ℝ)≤minorWeight p (43491/50000 : ℝ) (72291/50000 : ℝ) (72291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight29Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (43491/50000:ℚ))
    (RatInterval.point_contains (72291/50000:ℚ)) (RatInterval.point_contains (72291/50000:ℚ))
  have h0 : (((493830169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight29Corner1.range
    (RatInterval.point (43491/50000:ℚ)) (RatInterval.point (72291/50000:ℚ))
    (RatInterval.point (72291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight29Corner2 : MinorBoxPowers := ⟨⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(6464502826863,6468110223611),(6464502826863,6468110223611)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(12938592228030,12950460164888),(12938592228030,12950460164888)⟩,⟨(261186045497603,261393772158495),(261796534970511,262004896215570)⟩⟩
private theorem minor310Cell6Weight29Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (493830169/10000000000 : ℝ)≤minorWeight p (72291/50000 : ℝ) (43491/50000 : ℝ) (72291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight29Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (72291/50000:ℚ))
    (RatInterval.point_contains (43491/50000:ℚ)) (RatInterval.point_contains (72291/50000:ℚ))
  have h0 : (((493830169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight29Corner2.range
    (RatInterval.point (72291/50000:ℚ)) (RatInterval.point (43491/50000:ℚ))
    (RatInterval.point (72291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight29Corner3 : MinorBoxPowers := ⟨⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(31637113196013,31683803072182),(31637113196013,31683803072182)⟩,⟨(22905342211770,22972999252867),(22905342211770,22972999252867)⟩,⟨(438323044368444,438726994914742),(439410272730038,439815490742366)⟩⟩
private theorem minor310Cell6Weight29Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (493830169/10000000000 : ℝ)≤minorWeight p (72291/50000 : ℝ) (72291/50000 : ℝ) (72291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight29Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (72291/50000:ℚ))
    (RatInterval.point_contains (72291/50000:ℚ)) (RatInterval.point_contains (72291/50000:ℚ))
  have h0 : (((493830169/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight29Corner3.range
    (RatInterval.point (72291/50000:ℚ)) (RatInterval.point (72291/50000:ℚ))
    (RatInterval.point (72291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight29 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(43491/50000:ℚ), (72291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(43491/50000:ℚ), (72291/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(43491/50000:ℚ), (72291/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (493830169/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(43491/50000:ℚ), (72291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight29Corner0Sound p hp) (minor310Cell6Weight29Corner1Sound p hp) (minor310Cell6Weight29Corner2Sound p hp) (minor310Cell6Weight29Corner3Sound p hp)


private def minor310Cell6Weight30Corner0 : MinorBoxPowers := ⟨⟨(3540268202714,3544972288010),(3540268202714,3544972288010)⟩,⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(6067818707534,6078577868857),(6067818707534,6078577868857)⟩,⟨(44344622244967,44360718779719),(44385448478909,44401569789325)⟩⟩
private theorem minor310Cell6Weight30Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (115760007/1000000000 : ℝ)≤minorWeight p (107627/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight30Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (107627/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115760007/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight30Corner0.range
    (RatInterval.point (107627/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight30Corner1 : MinorBoxPowers := ⟨⟨(3540268202714,3544972288010),(3540268202714,3544972288010)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(7696421823109,7703571066434),(7696421823109,7703571066434)⟩,⟨(66398883597790,66429519650782),(66455341384165,66486017255630)⟩⟩
private theorem minor310Cell6Weight30Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (115760007/1000000000 : ℝ)≤minorWeight p (107627/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight30Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (107627/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115760007/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight30Corner1.range
    (RatInterval.point (107627/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight30Corner2 : MinorBoxPowers := ⟨⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(8494537960410,8499454217626),(8494537960410,8499454217626)⟩,⟨(62353379820152,62381193765377),(62387941153403,62415778942988)⟩⟩
private theorem minor310Cell6Weight30Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (115760007/1000000000 : ℝ)≤minorWeight p (145027/150000 : ℝ) (179/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight30Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (145027/150000:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115760007/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight30Corner2.range
    (RatInterval.point (145027/150000:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight30Corner3 : MinorBoxPowers := ⟨⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(10771623067762,10774472753212),(10771623067762,10774472753212)⟩,⟨(87294292622432,87340392386377),(87343263503334,87389401070916)⟩⟩
private theorem minor310Cell6Weight30Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (115760007/1000000000 : ℝ)≤minorWeight p (145027/150000 : ℝ) (221/200 : ℝ) (221/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight30Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (145027/150000:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (221/200:ℚ))
  have h0 : (((115760007/1000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight30Corner3.range
    (RatInterval.point (145027/150000:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (221/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight30 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(107627/150000:ℚ), (145027/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (115760007/1000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight30Corner0Sound p hp) (minor310Cell6Weight30Corner1Sound p hp) (minor310Cell6Weight30Corner2Sound p hp) (minor310Cell6Weight30Corner3Sound p hp)


private def minor310Cell6Weight31Corner0 : MinorBoxPowers := ⟨⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(7785970746885,7792883492893),(7785970746885,7792883492893)⟩,⟨(40920822621591,40934874874461),(40943073582744,40957138901812)⟩⟩
private theorem minor310Cell6Weight31Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1432252661/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (179/200 : ℝ) (145027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight31Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145027/150000:ℚ))
  have h0 : (((1432252661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight31Corner0.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight31Corner1 : MinorBoxPowers := ⟨⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(9875726032489,9876163980315),(9875726032489,9876163980315)⟩,⟨(62353379820152,62381193765377),(62387941153403,62415778942988)⟩⟩
private theorem minor310Cell6Weight31Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1432252661/10000000000 : ℝ)≤minorWeight p (179/200 : ℝ) (221/200 : ℝ) (145027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight31Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (179/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145027/150000:ℚ))
  have h0 : (((1432252661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight31Corner1.range
    (RatInterval.point (179/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight31Corner2 : MinorBoxPowers := ⟨⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(7068096243095,7071233238820),(7068096243095,7071233238820)⟩,⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(9875726032489,9876163980315),(9875726032489,9876163980315)⟩,⟨(62353379820152,62381193765377),(62387941153403,62415778942988)⟩⟩
private theorem minor310Cell6Weight31Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1432252661/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (179/200 : ℝ) (145027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight31Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (179/200:ℚ)) (RatInterval.point_contains (145027/150000:ℚ))
  have h0 : (((1432252661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight31Corner2.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (179/200:ℚ))
    (RatInterval.point (145027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight31Corner3 : MinorBoxPowers := ⟨⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(13660410698127,13665867500858),(13660410698127,13665867500858)⟩,⟨(8999089812728,9000303524857),(8999089812728,9000303524857)⟩,⟨(12516370231249,12526371834601),(12516370231249,12526371834601)⟩,⟨(87294292622432,87340392386377),(87343263503334,87389401070916)⟩⟩
private theorem minor310Cell6Weight31Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1432252661/10000000000 : ℝ)≤minorWeight p (221/200 : ℝ) (221/200 : ℝ) (145027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight31Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (221/200:ℚ))
    (RatInterval.point_contains (221/200:ℚ)) (RatInterval.point_contains (145027/150000:ℚ))
  have h0 : (((1432252661/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight31Corner3.range
    (RatInterval.point (221/200:ℚ)) (RatInterval.point (221/200:ℚ))
    (RatInterval.point (145027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight31 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/200:ℚ), (221/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(107627/150000:ℚ), (145027/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1432252661/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(107627/150000:ℚ), (145027/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight31Corner0Sound p hp) (minor310Cell6Weight31Corner1Sound p hp) (minor310Cell6Weight31Corner2Sound p hp) (minor310Cell6Weight31Corner3Sound p hp)


private theorem minor310Cell6Weight32First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(179/100 : ℝ)^p) (58123/150000 : ℝ) := by
  let v0 : ℝ := (179/100 : ℝ)
  have h0 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v2 : ℝ := (58123/150000 : ℝ)
  have h2 : (⟨(58123/150000:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58123/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (25863311607/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(12329426172729/2000000000000:ℚ), (30895432929117/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) (right:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12329426172729/2000000000000:ℚ), (31154066045187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4330710943171/625000000000:ℚ), (35141786498971/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(257654160321/5000000000000:ℚ), (25863311607/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) (right:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2125131514327/10000000000000:ℚ), (1067637503137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33578050042231/5000000000000:ℚ), (13631688296723/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33578050042231/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight32Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((58123/150000 : ℝ)^p+(179/100 : ℝ)^p) (58123/150000 : ℝ) := by
  let v0 : ℝ := (58123/150000 : ℝ)
  have h0 : (⟨(58123/150000:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58123/150000:ℚ)
  let v2 : ℝ := (179/100 : ℝ)
  have h2 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(257654160321/5000000000000:ℚ), (25863311607/500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) (right:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(12329426172729/2000000000000:ℚ), (30895432929117/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) (right:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(62162439184287/10000000000000:ℚ), (31154066045187/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(34935290821569/5000000000000:ℚ), (35141786498971/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2125131514327/10000000000000:ℚ), (1067637503137/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1058364166201/156250000000:ℚ), (13631688296723/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1058364166201/156250000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight32Data : MinorBoxPowers := ⟨⟨(515308320642,517266232140),(515308320642,517266232140)⟩,⟨(515308320642,517266232140),(515308320642,517266232140)⟩,⟨(61647130863645,61790865858234),(61647130863645,61790865858234)⟩,⟨(1177896842481,1186864673613),(1177896842481,1186864673613)⟩,⟨(218307586711235,218471664575066),(219172199532955,219337138485727)⟩⟩

private theorem minor310Cell6Weight32 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p) : minorWeight p x y z≤(27183313/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(179/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight32First p hp y hy)
  have boundY : minorWeight p (58123/150000 : ℝ) y (179/100 : ℝ)≤minorWeight p (58123/150000 : ℝ) (58123/150000 : ℝ) (179/100 : ℝ) := by
    rw [minorWeight_swap p (58123/150000 : ℝ) y,minorWeight_swap p (58123/150000 : ℝ) (58123/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(58123/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight32Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight32Data) (by decide +kernel) hp
    (RatInterval.point_contains (58123/150000:ℚ)) (RatInterval.point_contains (58123/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ))
  have exactUpper : ((minor310Cell6Weight32Data.range (RatInterval.point (58123/150000:ℚ)) (RatInterval.point (58123/150000:ℚ)) (RatInterval.point (179/100:ℚ))).hi:ℝ)≤
      (((27183313/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight33First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (58123/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (58123/150000 : ℝ)
  have h2 : (⟨(58123/150000:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58123/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(12329426172729/2000000000000:ℚ), (119470046323511/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) (right:=powerIntervalFromScaled (221/100:ℚ) (119091691295891,119470046323511)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(12329426172729/2000000000000:ℚ), (119470046323513/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(4330710943171/625000000000:ℚ), (134762212252923/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(257654160321/5000000000000:ℚ), (25863311607/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) (right:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2125131514327/10000000000000:ℚ), (1067637503137/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(33578050042231/5000000000000:ℚ), (33159270184649/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (33578050042231/5000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight33Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((58123/150000 : ℝ)^p+(0 : ℝ)^p) (179/100 : ℝ)≤0 := by
  let v0 : ℝ := (58123/150000 : ℝ)
  have h0 : (⟨(58123/150000:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (58123/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (179/100 : ℝ)
  have h4 : (⟨(179/100:ℚ), (179/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (179/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(257654160321/5000000000000:ℚ), (25863311607/500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) (right:=powerIntervalFromScaled (58123/150000:ℚ) (515308320642,517266232140)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(257654160321/5000000000000:ℚ), (258633116071/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(579206552401/10000000000000:ℚ), (583476309857/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(12329426172729/2000000000000:ℚ), (30895432929117/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) (right:=powerIntervalFromScaled (179/100:ℚ) (61647130863645,61790865858234)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(254232767681671/10000000000000:ℚ), (25507269426279/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-254493487710389/10000000000000:ℚ), (-126824645685907/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-126824645685907/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight33Data : MinorBoxPowers := ⟨⟨(515308320642,517266232140),(515308320642,517266232140)⟩,⟨(61647130863645,61790865858234),(61647130863645,61790865858234)⟩,⟨(0,2),(0,2)⟩,⟨(6618687062580,6628380157708),(6618687062580,6628380157708)⟩,⟨(215300895543223,215461985494088),(216149264556628,216311196547004)⟩⟩

private theorem minor310Cell6Weight33 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(307865889/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (58123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(179/100:ℚ), (221/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight33First p hp y hy)
  have boundY : minorWeight p (58123/150000 : ℝ) y (0 : ℝ)≤minorWeight p (58123/150000 : ℝ) (179/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (58123/150000 : ℝ) y,minorWeight_swap p (58123/150000 : ℝ) (179/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(179/100 : ℝ)) (by norm_num : 0≤(58123/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight33Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight33Data) (by decide +kernel) hp
    (RatInterval.point_contains (58123/150000:ℚ)) (RatInterval.point_contains (179/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight33Data.range (RatInterval.point (58123/150000:ℚ)) (RatInterval.point (179/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((307865889/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight34Corner0 : MinorBoxPowers := ⟨⟨(5440311391022,5444548056442),(5440311391022,5444548056442)⟩,⟨(5440311391022,5444548056442),(5440311391022,5444548056442)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(6446508388426,6456552789105),(6446508388426,6456552789105)⟩,⟨(128967606761922,129047985659139),(129272649365378,129353292843525)⟩⟩
private theorem minor310Cell6Weight34Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (422581263/10000000000 : ℝ)≤minorWeight p (123473/150000 : ℝ) (123473/150000 : ℝ) (223873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight34Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (123473/150000:ℚ))
    (RatInterval.point_contains (123473/150000:ℚ)) (RatInterval.point_contains (223873/150000:ℚ))
  have h0 : (((422581263/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight34Corner0.range
    (RatInterval.point (123473/150000:ℚ)) (RatInterval.point (123473/150000:ℚ))
    (RatInterval.point (223873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight34Corner1 : MinorBoxPowers := ⟨⟨(5440311391022,5444548056442),(5440311391022,5444548056442)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(12603051476772,12613432136564),(12603051476772,12613432136564)⟩,⟨(297222046707020,297467801642117),(297993132581824,298239713369676)⟩⟩
private theorem minor310Cell6Weight34Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (422581263/10000000000 : ℝ)≤minorWeight p (123473/150000 : ℝ) (223873/150000 : ℝ) (223873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight34Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (123473/150000:ℚ))
    (RatInterval.point_contains (223873/150000:ℚ)) (RatInterval.point_contains (223873/150000:ℚ))
  have h0 : (((422581263/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight34Corner1.range
    (RatInterval.point (123473/150000:ℚ)) (RatInterval.point (223873/150000:ℚ))
    (RatInterval.point (223873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight34Corner2 : MinorBoxPowers := ⟨⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(5440311391022,5444548056442),(5440311391022,5444548056442)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(12603051476772,12613432136564),(12603051476772,12613432136564)⟩,⟨(297222046707020,297467801642117),(297993132581824,298239713369676)⟩⟩
private theorem minor310Cell6Weight34Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (422581263/10000000000 : ℝ)≤minorWeight p (223873/150000 : ℝ) (123473/150000 : ℝ) (223873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight34Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (223873/150000:ℚ))
    (RatInterval.point_contains (123473/150000:ℚ)) (RatInterval.point_contains (223873/150000:ℚ))
  have h0 : (((422581263/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight34Corner2.range
    (RatInterval.point (223873/150000:ℚ)) (RatInterval.point (123473/150000:ℚ))
    (RatInterval.point (223873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight34Corner3 : MinorBoxPowers := ⟨⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(34937858132038,34993865547006),(34937858132038,34993865547006)⟩,⟨(24600884049809,24679820559805),(24600884049809,24679820559805)⟩,⟨(517841591923797,518339881286112),(519236885351738,519736858099574)⟩⟩
private theorem minor310Cell6Weight34Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (422581263/10000000000 : ℝ)≤minorWeight p (223873/150000 : ℝ) (223873/150000 : ℝ) (223873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight34Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (223873/150000:ℚ))
    (RatInterval.point_contains (223873/150000:ℚ)) (RatInterval.point_contains (223873/150000:ℚ))
  have h0 : (((422581263/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight34Corner3.range
    (RatInterval.point (223873/150000:ℚ)) (RatInterval.point (223873/150000:ℚ))
    (RatInterval.point (223873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight34 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(123473/150000:ℚ), (223873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(123473/150000:ℚ), (223873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(123473/150000:ℚ), (223873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (422581263/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(123473/150000:ℚ), (223873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight34Corner0Sound p hp) (minor310Cell6Weight34Corner1Sound p hp) (minor310Cell6Weight34Corner2Sound p hp) (minor310Cell6Weight34Corner3Sound p hp)


private def minor310Cell6Weight35Corner0 : MinorBoxPowers := ⟨⟨(3289340117996,3294020440888),(3289340117996,3294020440888)⟩,⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(5797479369282,5808697885642),(5797479369282,5808697885642)⟩,⟨(44261131810504,44277177707089),(44305829022293,44321902023618)⟩⟩
private theorem minor310Cell6Weight35Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (544561119/5000000000 : ℝ)≤minorWeight p (105127/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight35Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (105127/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((544561119/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight35Corner0.range
    (RatInterval.point (105127/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight35Corner1 : MinorBoxPowers := ⟨⟨(3289340117996,3294020440888),(3289340117996,3294020440888)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(7609930443418,7617304611056),(7609930443418,7617304611056)⟩,⟨(69774141099770,69807177872899),(69839059339307,69872142683411)⟩⟩
private theorem minor310Cell6Weight35Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (544561119/5000000000 : ℝ)≤minorWeight p (105127/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight35Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (105127/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((544561119/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight35Corner1.range
    (RatInterval.point (105127/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight35Corner2 : MinorBoxPowers := ⟨⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(8496353597541,8501264462724),(8496353597541,8501264462724)⟩,⟨(64903721294298,64933307132099),(64941401951926,64971014154593)⟩⟩
private theorem minor310Cell6Weight35Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (544561119/5000000000 : ℝ)≤minorWeight p (147527/150000 : ℝ) (22/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight35Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (147527/150000:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((544561119/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight35Corner2.range
    (RatInterval.point (147527/150000:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight35Corner3 : MinorBoxPowers := ⟨⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(11148233608734,11152546784827),(11148233608734,11152546784827)⟩,⟨(94140256735065,94191704666951),(94196678898147,94248171424854)⟩⟩
private theorem minor310Cell6Weight35Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (544561119/5000000000 : ℝ)≤minorWeight p (147527/150000 : ℝ) (28/25 : ℝ) (28/25 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight35Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (147527/150000:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (28/25:ℚ))
  have h0 : (((544561119/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight35Corner3.range
    (RatInterval.point (147527/150000:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (28/25:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight35 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(105127/150000:ℚ), (147527/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (544561119/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight35Corner0Sound p hp) (minor310Cell6Weight35Corner1Sound p hp) (minor310Cell6Weight35Corner2Sound p hp) (minor310Cell6Weight35Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private def minor310Cell6Weight36Corner0 : MinorBoxPowers := ⟨⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(7494676787440,7502345266342),(7494676787440,7502345266342)⟩,⟨(40228647290553,40242294565846),(40250749370721,40264409532872)⟩⟩
private theorem minor310Cell6Weight36Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1368891989/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (22/25 : ℝ) (147527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight36Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (147527/150000:ℚ))
  have h0 : (((1368891989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight36Corner0.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (147527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight36Corner1 : MinorBoxPowers := ⟨⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(9837718328161,9838289116791),(9837718328161,9838289116791)⟩,⟨(64903721294298,64933307132099),(64941401951926,64971014154593)⟩⟩
private theorem minor310Cell6Weight36Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1368891989/10000000000 : ℝ)≤minorWeight p (22/25 : ℝ) (28/25 : ℝ) (147527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight36Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (22/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (147527/150000:ℚ))
  have h0 : (((1368891989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight36Corner1.range
    (RatInterval.point (22/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (147527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight36Corner2 : MinorBoxPowers := ⟨⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(6704120295853,6707549213643),(6704120295853,6707549213643)⟩,⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(9837718328161,9838289116791),(9837718328161,9838289116791)⟩,⟨(64903721294298,64933307132099),(64941401951926,64971014154593)⟩⟩
private theorem minor310Cell6Weight36Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1368891989/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (22/25 : ℝ) (147527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight36Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (22/25:ℚ)) (RatInterval.point_contains (147527/150000:ℚ))
  have h0 : (((1368891989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight36Corner2.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (22/25:ℚ))
    (RatInterval.point (147527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight36Corner3 : MinorBoxPowers := ⟨⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(14248104864322,14254565204467),(14248104864322,14254565204467)⟩,⟨(9493287382635,9493918672463),(9493287382635,9493918672463)⟩,⟨(12901556687852,12913258923512),(12901556687852,12913258923512)⟩,⟨(94140256735065,94191704666951),(94196678898147,94248171424854)⟩⟩
private theorem minor310Cell6Weight36Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1368891989/10000000000 : ℝ)≤minorWeight p (28/25 : ℝ) (28/25 : ℝ) (147527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight36Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (28/25:ℚ))
    (RatInterval.point_contains (28/25:ℚ)) (RatInterval.point_contains (147527/150000:ℚ))
  have h0 : (((1368891989/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight36Corner3.range
    (RatInterval.point (28/25:ℚ)) (RatInterval.point (28/25:ℚ))
    (RatInterval.point (147527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight36 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(22/25:ℚ), (28/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(105127/150000:ℚ), (147527/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1368891989/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(105127/150000:ℚ), (147527/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight36Corner0Sound p hp) (minor310Cell6Weight36Corner1Sound p hp) (minor310Cell6Weight36Corner2Sound p hp) (minor310Cell6Weight36Corner3Sound p hp)


private theorem minor310Cell6Weight37First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(44/25 : ℝ)^p) (62873/150000 : ℝ) := by
  let v0 : ℝ := (44/25 : ℝ)
  have h0 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v2 : ℝ := (62873/150000 : ℝ)
  have h2 : (⟨(62873/150000:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62873/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (661139363539/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(58476527386723/10000000000000:ℚ), (14652226839129/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) (right:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58476527386723/10000000000000:ℚ), (11854009344011/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16431904195669/2500000000000:ℚ), (66856612700223/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(658843866239/10000000000000:ℚ), (661139363539/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) (right:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2717072104369/10000000000000:ℚ), (2729183292689/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62998433489987/10000000000000:ℚ), (32069770297927/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62998433489987/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight37Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((62873/150000 : ℝ)^p+(44/25 : ℝ)^p) (62873/150000 : ℝ) := by
  let v0 : ℝ := (62873/150000 : ℝ)
  have h0 : (⟨(62873/150000:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62873/150000:ℚ)
  let v2 : ℝ := (44/25 : ℝ)
  have h2 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(658843866239/10000000000000:ℚ), (661139363539/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) (right:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(58476527386723/10000000000000:ℚ), (14652226839129/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) (right:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(29567685626481/5000000000000:ℚ), (11854009344011/2000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(66468157288329/10000000000000:ℚ), (66856612700223/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(2717072104369/10000000000000:ℚ), (2729183292689/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(1593474349891/250000000000:ℚ), (32069770297927/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (1593474349891/250000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight37Data : MinorBoxPowers := ⟨⟨(658843866239,661139363539),(658843866239,661139363539)⟩,⟨(658843866239,661139363539),(658843866239,661139363539)⟩,⟨(58476527386723,58608907356516),(58476527386723,58608907356516)⟩,⟨(1406284911551,1416101339932),(1406284911551,1416101339932)⟩,⟨(201700906236296,201848611237941),(202477686129653,202626149744777)⟩⟩

private theorem minor310Cell6Weight37 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p) : minorWeight p x y z≤(35103991/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(44/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight37First p hp y hy)
  have boundY : minorWeight p (62873/150000 : ℝ) y (44/25 : ℝ)≤minorWeight p (62873/150000 : ℝ) (62873/150000 : ℝ) (44/25 : ℝ) := by
    rw [minorWeight_swap p (62873/150000 : ℝ) y,minorWeight_swap p (62873/150000 : ℝ) (62873/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(62873/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight37Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight37Data) (by decide +kernel) hp
    (RatInterval.point_contains (62873/150000:ℚ)) (RatInterval.point_contains (62873/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ))
  have exactUpper : ((minor310Cell6Weight37Data.range (RatInterval.point (62873/150000:ℚ)) (RatInterval.point (62873/150000:ℚ)) (RatInterval.point (44/25:ℚ))).hi:ℝ)≤
      (((35103991/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight38First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (62873/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (62873/150000 : ℝ)
  have h2 : (⟨(62873/150000:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62873/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(58476527386723/10000000000000:ℚ), (31154143072007/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) (right:=powerIntervalFromScaled (56/25:ℚ) (124215218967464,124616572288028)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(58476527386723/10000000000000:ℚ), (12461657228803/1000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(16431904195669/2500000000000:ℚ), (70283746770449/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(658843866239/10000000000000:ℚ), (661139363539/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) (right:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(2717072104369/10000000000000:ℚ), (2729183292689/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(62998433489987/10000000000000:ℚ), (137850421436529/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (62998433489987/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight38Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((62873/150000 : ℝ)^p+(0 : ℝ)^p) (44/25 : ℝ)≤0 := by
  let v0 : ℝ := (62873/150000 : ℝ)
  have h0 : (⟨(62873/150000:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (62873/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (44/25 : ℝ)
  have h4 : (⟨(44/25:ℚ), (44/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (44/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(658843866239/10000000000000:ℚ), (661139363539/10000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) (right:=powerIntervalFromScaled (62873/150000:ℚ) (658843866239,661139363539)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(658843866239/10000000000000:ℚ), (661139363541/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(185135126413/2500000000000:ℚ), (29830608083/400000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(58476527386723/10000000000000:ℚ), (14652226839129/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) (right:=powerIntervalFromScaled (44/25:ℚ) (58476527386723,58608907356516)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(48231439788569/2000000000000:ℚ), (241937569567699/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-241197029062047/10000000000000:ℚ), (-24041143374077/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-24041143374077/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight38Data : MinorBoxPowers := ⟨⟨(658843866239,661139363539),(658843866239,661139363539)⟩,⟨(58476527386723,58608907356516),(58476527386723,58608907356516)⟩,⟨(0,2),(0,2)⟩,⟨(7095368373598,7104007405275),(7095368373598,7104007405275)⟩,⟨(197981425995985,198125508665440),(198739452572395,198884272097277)⟩⟩

private theorem minor310Cell6Weight38 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(179410957/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (62873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(44/25:ℚ), (56/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight38First p hp y hy)
  have boundY : minorWeight p (62873/150000 : ℝ) y (0 : ℝ)≤minorWeight p (62873/150000 : ℝ) (44/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (62873/150000 : ℝ) y,minorWeight_swap p (62873/150000 : ℝ) (44/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(44/25 : ℝ)) (by norm_num : 0≤(62873/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight38Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight38Data) (by decide +kernel) hp
    (RatInterval.point_contains (62873/150000:ℚ)) (RatInterval.point_contains (44/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight38Data.range (RatInterval.point (62873/150000:ℚ)) (RatInterval.point (44/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((179410957/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight39Corner0 : MinorBoxPowers := ⟨⟨(4532514065051,4537102851991),(4532514065051,4537102851991)⟩,⟨(4532514065051,4537102851991),(4532514065051,4537102851991)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(5651221243147,5662669802140),(5651221243147,5662669802140)⟩,⟨(137164248992900,137251797165075),(137530873848155,137618745538249)⟩⟩
private theorem minor310Cell6Weight39Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (358998283/10000000000 : ℝ)≤minorWeight p (116473/150000 : ℝ) (116473/150000 : ℝ) (230873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight39Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (116473/150000:ℚ))
    (RatInterval.point_contains (116473/150000:ℚ)) (RatInterval.point_contains (230873/150000:ℚ))
  have h0 : (((358998283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight39Corner0.range
    (RatInterval.point (116473/150000:ℚ)) (RatInterval.point (116473/150000:ℚ))
    (RatInterval.point (230873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight39Corner1 : MinorBoxPowers := ⟨⟨(4532514065051,4537102851991),(4532514065051,4537102851991)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(12218431552687,12227146727281),(12218431552687,12227146727281)⟩,⟨(339094210002984,339385485735255),(340055574090197,340347910404159)⟩⟩
private theorem minor310Cell6Weight39Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (358998283/10000000000 : ℝ)≤minorWeight p (116473/150000 : ℝ) (230873/150000 : ℝ) (230873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight39Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (116473/150000:ℚ))
    (RatInterval.point_contains (230873/150000:ℚ)) (RatInterval.point_contains (230873/150000:ℚ))
  have h0 : (((358998283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight39Corner1.range
    (RatInterval.point (116473/150000:ℚ)) (RatInterval.point (230873/150000:ℚ))
    (RatInterval.point (230873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight39Corner2 : MinorBoxPowers := ⟨⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(4532514065051,4537102851991),(4532514065051,4537102851991)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(12218431552687,12227146727281),(12218431552687,12227146727281)⟩,⟨(339094210002984,339385485735255),(340055574090197,340347910404159)⟩⟩
private theorem minor310Cell6Weight39Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (358998283/10000000000 : ℝ)≤minorWeight p (230873/150000 : ℝ) (116473/150000 : ℝ) (230873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight39Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (230873/150000:ℚ))
    (RatInterval.point_contains (116473/150000:ℚ)) (RatInterval.point_contains (230873/150000:ℚ))
  have h0 : (((358998283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight39Corner2.range
    (RatInterval.point (230873/150000:ℚ)) (RatInterval.point (116473/150000:ℚ))
    (RatInterval.point (230873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight39Corner3 : MinorBoxPowers := ⟨⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(38465254980740,38531662107555),(38465254980740,38531662107555)⟩,⟨(26363901626640,26455010458436),(26363901626640,26455010458436)⟩,⟨(608653577714464,609263237656707),(610419834397648,611031694953828)⟩⟩
private theorem minor310Cell6Weight39Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (358998283/10000000000 : ℝ)≤minorWeight p (230873/150000 : ℝ) (230873/150000 : ℝ) (230873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight39Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (230873/150000:ℚ))
    (RatInterval.point_contains (230873/150000:ℚ)) (RatInterval.point_contains (230873/150000:ℚ))
  have h0 : (((358998283/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight39Corner3.range
    (RatInterval.point (230873/150000:ℚ)) (RatInterval.point (230873/150000:ℚ))
    (RatInterval.point (230873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight39 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(116473/150000:ℚ), (230873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(116473/150000:ℚ), (230873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(116473/150000:ℚ), (230873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (358998283/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(116473/150000:ℚ), (230873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight39Corner0Sound p hp) (minor310Cell6Weight39Corner1Sound p hp) (minor310Cell6Weight39Corner2Sound p hp) (minor310Cell6Weight39Corner3Sound p hp)


private def minor310Cell6Weight40Corner0 : MinorBoxPowers := ⟨⟨(3050794340638,3055429381687),(3050794340638,3055429381687)⟩,⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(5533836861173,5545460369447),(5533836861173,5545460369447)⟩,⟨(44307444482869,44323518464027),(44356081605951,44372185093966)⟩⟩
private theorem minor310Cell6Weight40Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (5114291/50000000 : ℝ)≤minorWeight p (34209/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight40Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (34209/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((5114291/50000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight40Corner0.range
    (RatInterval.point (34209/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight40Corner1 : MinorBoxPowers := ⟨⟨(3050794340638,3055429381687),(3050794340638,3055429381687)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(7518089897361,7525699092940),(7518089897361,7525699092940)⟩,⟨(73390986798306,73426640283575),(73465095301963,73500802865090)⟩⟩
private theorem minor310Cell6Weight40Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (5114291/50000000 : ℝ)≤minorWeight p (34209/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight40Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (34209/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((5114291/50000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight40Corner1.range
    (RatInterval.point (34209/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight40Corner2 : MinorBoxPowers := ⟨⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(8492632677641,8497554591642),(8492632677641,8497554591642)⟩,⟨(67670246518429,67701782053996),(67711113612360,67742678158390)⟩⟩
private theorem minor310Cell6Weight40Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (5114291/50000000 : ℝ)≤minorWeight p (50009/50000 : ℝ) (173/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight40Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (50009/50000:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((5114291/50000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight40Corner2.range
    (RatInterval.point (50009/50000:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight40Corner3 : MinorBoxPowers := ⟨⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(11531962113524,11537813191380),(11531962113524,11537813191380)⟩,⟨(101417142633121,101474408405333),(101481752430324,101539070442110)⟩⟩
private theorem minor310Cell6Weight40Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (5114291/50000000 : ℝ)≤minorWeight p (50009/50000 : ℝ) (227/200 : ℝ) (227/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight40Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (50009/50000:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (227/200:ℚ))
  have h0 : (((5114291/50000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight40Corner3.range
    (RatInterval.point (50009/50000:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (227/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight40 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(34209/50000:ℚ), (50009/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (5114291/50000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight40Corner0Sound p hp) (minor310Cell6Weight40Corner1Sound p hp) (minor310Cell6Weight40Corner2Sound p hp) (minor310Cell6Weight40Corner3Sound p hp)


private def minor310Cell6Weight41Corner0 : MinorBoxPowers := ⟨⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(7209552993508,7217922415612),(7209552993508,7217922415612)⟩,⟨(39670488803570,39683811624337),(39692146763347,39705482138236)⟩⟩
private theorem minor310Cell6Weight41Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1309174427/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (173/200 : ℝ) (50009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight41Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50009/50000:ℚ))
  have h0 : (((1309174427/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight41Corner0.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight41Corner1 : MinorBoxPowers := ⟨⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(9794663067370,9795383711579),(9794663067370,9795383711579)⟩,⟨(67670246518429,67701782053996),(67711113612360,67742678158390)⟩⟩
private theorem minor310Cell6Weight41Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1309174427/10000000000 : ℝ)≤minorWeight p (173/200 : ℝ) (227/200 : ℝ) (50009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight41Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (173/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50009/50000:ℚ))
  have h0 : (((1309174427/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight41Corner1.range
    (RatInterval.point (173/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight41Corner2 : MinorBoxPowers := ⟨⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(6353110134887,6356796662878),(6353110134887,6356796662878)⟩,⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(9794663067370,9795383711579),(9794663067370,9795383711579)⟩,⟨(67670246518429,67701782053996),(67711113612360,67742678158390)⟩⟩
private theorem minor310Cell6Weight41Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1309174427/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (173/200 : ℝ) (50009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight41Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (173/200:ℚ)) (RatInterval.point_contains (50009/50000:ℚ))
  have h0 : (((1309174427/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight41Corner2.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (173/200:ℚ))
    (RatInterval.point (50009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight41Corner3 : MinorBoxPowers := ⟨⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(14852756850395,14860282132024),(14852756850395,14860282132024)⟩,⟨(10005624275002,10005631478409),(10005624275002,10005631478409)⟩,⟨(13293235439814,13306709124644),(13293235439814,13306709124644)⟩,⟨(101417142633121,101474408405333),(101481752430324,101539070442110)⟩⟩
private theorem minor310Cell6Weight41Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1309174427/10000000000 : ℝ)≤minorWeight p (227/200 : ℝ) (227/200 : ℝ) (50009/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight41Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (227/200:ℚ))
    (RatInterval.point_contains (227/200:ℚ)) (RatInterval.point_contains (50009/50000:ℚ))
  have h0 : (((1309174427/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight41Corner3.range
    (RatInterval.point (227/200:ℚ)) (RatInterval.point (227/200:ℚ))
    (RatInterval.point (50009/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight41 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/200:ℚ), (227/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(34209/50000:ℚ), (50009/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1309174427/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(34209/50000:ℚ), (50009/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight41Corner0Sound p hp) (minor310Cell6Weight41Corner1Sound p hp) (minor310Cell6Weight41Corner2Sound p hp) (minor310Cell6Weight41Corner3Sound p hp)


private theorem minor310Cell6Weight42First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(173/100 : ℝ)^p) (22541/50000 : ℝ) := by
  let v0 : ℝ := (173/100 : ℝ)
  have h0 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v2 : ℝ := (22541/50000 : ℝ)
  have h2 : (⟨(22541/50000:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22541/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (207513294973/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(11083732144449/2000000000000:ℚ), (27770149317851/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) (right:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11083732144449/2000000000000:ℚ), (28185175907797/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62290574651803/10000000000000:ℚ), (63585756847991/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206853054853/2500000000000:ℚ), (207513294973/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) (right:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(682449598571/2000000000000:ℚ), (685291905319/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7358014390651/1250000000000:ℚ), (1880422151723/312500000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7358014390651/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight42Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((22541/50000 : ℝ)^p+(173/100 : ℝ)^p) (22541/50000 : ℝ) := by
  let v0 : ℝ := (22541/50000 : ℝ)
  have h0 : (⟨(22541/50000:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22541/50000:ℚ)
  let v2 : ℝ := (173/100 : ℝ)
  have h2 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(206853054853/2500000000000:ℚ), (207513294973/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) (right:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(11083732144449/2000000000000:ℚ), (27770149317851/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) (right:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(56246072941657/10000000000000:ℚ), (28185175907797/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(31610292993211/5000000000000:ℚ), (63585756847991/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(682449598571/2000000000000:ℚ), (685291905319/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(59794126459827/10000000000000:ℚ), (1880422151723/312500000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (59794126459827/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight42Data : MinorBoxPowers := ⟨⟨(827412219412,830053179892),(827412219412,830053179892)⟩,⟨(827412219412,830053179892),(827412219412,830053179892)⟩,⟨(55418660722245,55540298635702),(55418660722245,55540298635702)⟩,⟨(1657414607150,1668011869212),(1657414607150,1668011869212)⟩,⟨(186522959259847,186655991315639),(187220289207031,187353988969127)⟩⟩

private theorem minor310Cell6Weight42 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p) : minorWeight p x y z≤(715413/80000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(173/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight42First p hp y hy)
  have boundY : minorWeight p (22541/50000 : ℝ) y (173/100 : ℝ)≤minorWeight p (22541/50000 : ℝ) (22541/50000 : ℝ) (173/100 : ℝ) := by
    rw [minorWeight_swap p (22541/50000 : ℝ) y,minorWeight_swap p (22541/50000 : ℝ) (22541/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(22541/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight42Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight42Data) (by decide +kernel) hp
    (RatInterval.point_contains (22541/50000:ℚ)) (RatInterval.point_contains (22541/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ))
  have exactUpper : ((minor310Cell6Weight42Data.range (RatInterval.point (22541/50000:ℚ)) (RatInterval.point (22541/50000:ℚ)) (RatInterval.point (173/100:ℚ))).hi:ℝ)≤
      (((715413/80000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight43First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (22541/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (22541/50000 : ℝ)
  have h2 : (⟨(22541/50000:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22541/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(11083732144449/2000000000000:ℚ), (32477971021269/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) (right:=powerIntervalFromScaled (227/100:ℚ) (129486585199283,129911884085076)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(11083732144449/2000000000000:ℚ), (64955942042539/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(62290574651803/10000000000000:ℚ), (4579393913999/312500000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(206853054853/2500000000000:ℚ), (207513294973/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) (right:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(682449598571/2000000000000:ℚ), (685291905319/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(7358014390651/1250000000000:ℚ), (143128357255113/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (7358014390651/1250000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight43Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((22541/50000 : ℝ)^p+(0 : ℝ)^p) (173/100 : ℝ)≤0 := by
  let v0 : ℝ := (22541/50000 : ℝ)
  have h0 : (⟨(22541/50000:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (22541/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (173/100 : ℝ)
  have h4 : (⟨(173/100:ℚ), (173/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (173/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(206853054853/2500000000000:ℚ), (207513294973/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) (right:=powerIntervalFromScaled (22541/50000:ℚ) (827412219412,830053179892)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(206853054853/2500000000000:ℚ), (415026589947/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(930011334619/10000000000000:ℚ), (936299986921/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(11083732144449/2000000000000:ℚ), (27770149317851/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) (right:=powerIntervalFromScaled (173/100:ℚ) (55418660722245,55540298635702)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(114273278409269/5000000000000:ℚ), (114635176384089/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-228340341433559/10000000000000:ℚ), (-227610256831617/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-227610256831617/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight43Data : MinorBoxPowers := ⟨⟨(827412219412,830053179892),(827412219412,830053179892)⟩,⟨(55418660722245,55540298635702),(55418660722245,55540298635702)⟩,⟨(0,2),(0,2)⟩,⟨(7554949841876,7562465183673),(7554949841876,7562465183673)⟩,⟨(182002800925678,182131520372430),(182678871434163,182808234183713)⟩⟩

private theorem minor310Cell6Weight43 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(415513671/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (22541/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(173/100:ℚ), (227/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight43First p hp y hy)
  have boundY : minorWeight p (22541/50000 : ℝ) y (0 : ℝ)≤minorWeight p (22541/50000 : ℝ) (173/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (22541/50000 : ℝ) y,minorWeight_swap p (22541/50000 : ℝ) (173/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(173/100 : ℝ)) (by norm_num : 0≤(22541/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight43Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight43Data) (by decide +kernel) hp
    (RatInterval.point_contains (22541/50000:ℚ)) (RatInterval.point_contains (173/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight43Data.range (RatInterval.point (22541/50000:ℚ)) (RatInterval.point (173/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((415513671/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight44Corner0 : MinorBoxPowers := ⟨⟨(3733695524275,3738402307928),(3733695524275,3738402307928)⟩,⟨(3733695524275,3738402307928),(3733695524275,3738402307928)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(4913769224180,4926165857157),(4913769224180,4926165857157)⟩,⟨(147818652755118,147915697543202),(148255492895515,148352931145939)⟩⟩
private theorem minor310Cell6Weight44Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (37874047/1250000000 : ℝ)≤minorWeight p (36491/50000 : ℝ) (36491/50000 : ℝ) (79291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight44Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (36491/50000:ℚ))
    (RatInterval.point_contains (36491/50000:ℚ)) (RatInterval.point_contains (79291/50000:ℚ))
  have h0 : (((37874047/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight44Corner0.range
    (RatInterval.point (36491/50000:ℚ)) (RatInterval.point (36491/50000:ℚ))
    (RatInterval.point (79291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight44Corner1 : MinorBoxPowers := ⟨⟨(3733695524275,3738402307928),(3733695524275,3738402307928)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(11785279538724,11792170957260),(11785279538724,11792170957260)⟩,⟨(387430045228674,387775431663157),(388616172226193,388962905792023)⟩⟩
private theorem minor310Cell6Weight44Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (37874047/1250000000 : ℝ)≤minorWeight p (36491/50000 : ℝ) (79291/50000 : ℝ) (79291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight44Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (36491/50000:ℚ))
    (RatInterval.point_contains (79291/50000:ℚ)) (RatInterval.point_contains (79291/50000:ℚ))
  have h0 : (((37874047/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight44Corner1.range
    (RatInterval.point (36491/50000:ℚ)) (RatInterval.point (79291/50000:ℚ))
    (RatInterval.point (79291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight44Corner2 : MinorBoxPowers := ⟨⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(3733695524275,3738402307928),(3733695524275,3738402307928)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(11785279538724,11792170957260),(11785279538724,11792170957260)⟩,⟨(387430045228674,387775431663157),(388616172226193,388962905792023)⟩⟩
private theorem minor310Cell6Weight44Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (37874047/1250000000 : ℝ)≤minorWeight p (79291/50000 : ℝ) (36491/50000 : ℝ) (79291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight44Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (79291/50000:ℚ))
    (RatInterval.point_contains (36491/50000:ℚ)) (RatInterval.point_contains (79291/50000:ℚ))
  have h0 : (((37874047/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight44Corner2.range
    (RatInterval.point (79291/50000:ℚ)) (RatInterval.point (36491/50000:ℚ))
    (RatInterval.point (79291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight44Corner3 : MinorBoxPowers := ⟨⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(42227284550943,42305240698144),(42227284550943,42305240698144)⟩,⟨(28194912196095,28299110019437),(28194912196095,28299110019437)⟩,⟨(711946327085931,712686671706393),(714155652476323,714898834286665)⟩⟩
private theorem minor310Cell6Weight44Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (37874047/1250000000 : ℝ)≤minorWeight p (79291/50000 : ℝ) (79291/50000 : ℝ) (79291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight44Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (79291/50000:ℚ))
    (RatInterval.point_contains (79291/50000:ℚ)) (RatInterval.point_contains (79291/50000:ℚ))
  have h0 : (((37874047/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight44Corner3.range
    (RatInterval.point (79291/50000:ℚ)) (RatInterval.point (79291/50000:ℚ))
    (RatInterval.point (79291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight44 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(36491/50000:ℚ), (79291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(36491/50000:ℚ), (79291/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(36491/50000:ℚ), (79291/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (37874047/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(36491/50000:ℚ), (79291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight44Corner0Sound p hp) (minor310Cell6Weight44Corner1Sound p hp) (minor310Cell6Weight44Corner2Sound p hp) (minor310Cell6Weight44Corner3Sound p hp)


private def minor310Cell6Weight45Corner0 : MinorBoxPowers := ⟨⟨(2824299232090,2828869206264),(2824299232090,2828869206264)⟩,⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(5276857497830,5288832959930),(5276857497830,5288832959930)⟩,⟨(44482725613577,44498905994134),(44535400742350,44551613130776)⟩⟩
private theorem minor310Cell6Weight45Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (479495441/5000000000 : ℝ)≤minorWeight p (100127/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight45Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (100127/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((479495441/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight45Corner0.range
    (RatInterval.point (100127/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight45Corner1 : MinorBoxPowers := ⟨⟨(2824299232090,2828869206264),(2824299232090,2828869206264)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(7420923965958,7428777496295),(7420923965958,7428777496295)⟩,⟨(77259980360831,77298481062869),(77344070003809,77382633121316)⟩⟩
private theorem minor310Cell6Weight45Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (479495441/5000000000 : ℝ)≤minorWeight p (100127/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight45Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (100127/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((479495441/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight45Corner1.range
    (RatInterval.point (100127/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight45Corner2 : MinorBoxPowers := ⟨⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(8483376026588,8488325402072),(8483376026588,8488325402072)⟩,⟨(70660161316771,70693834967617),(70709349625552,70743058712997)⟩⟩
private theorem minor310Cell6Weight45Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (479495441/5000000000 : ℝ)≤minorWeight p (152527/150000 : ℝ) (17/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight45Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (152527/150000:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((479495441/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight45Corner2.range
    (RatInterval.point (152527/150000:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight45Corner3 : MinorBoxPowers := ⟨⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(11922834622661,11930299139942),(11922834622661,11930299139942)⟩,⟨(109142504237224,109206085668525),(109222117970506,109285765198867)⟩⟩
private theorem minor310Cell6Weight45Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (479495441/5000000000 : ℝ)≤minorWeight p (152527/150000 : ℝ) (23/20 : ℝ) (23/20 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight45Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (152527/150000:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (23/20:ℚ))
  have h0 : (((479495441/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight45Corner3.range
    (RatInterval.point (152527/150000:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (23/20:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight45 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(100127/150000:ℚ), (152527/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (479495441/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight45Corner0Sound p hp) (minor310Cell6Weight45Corner1Sound p hp) (minor310Cell6Weight45Corner2Sound p hp) (minor310Cell6Weight45Corner3Sound p hp)


private def minor310Cell6Weight46Corner0 : MinorBoxPowers := ⟨⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(6930572267303,6939588921029),(6930572267303,6939588921029)⟩,⟨(39241721952333,39254796832205),(39266635147631,39279724402797)⟩⟩
private theorem minor310Cell6Weight46Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (156601227/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (17/20 : ℝ) (152527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight46Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (152527/150000:ℚ))
  have h0 : (((156601227/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight46Corner0.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (152527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight46Corner1 : MinorBoxPowers := ⟨⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(9746567887684,9747455138148),(9746567887684,9747455138148)⟩,⟨(70660161316771,70693834967617),(70709349625552,70743058712997)⟩⟩
private theorem minor310Cell6Weight46Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (156601227/1250000000 : ℝ)≤minorWeight p (17/20 : ℝ) (23/20 : ℝ) (152527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight46Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (17/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (152527/150000:ℚ))
  have h0 : (((156601227/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight46Corner1.range
    (RatInterval.point (17/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (152527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight46Corner2 : MinorBoxPowers := ⟨⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(6014816738362,6018728095876),(6014816738362,6018728095876)⟩,⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(9746567887684,9747455138148),(9746567887684,9747455138148)⟩,⟨(70660161316771,70693834967617),(70709349625552,70743058712997)⟩⟩
private theorem minor310Cell6Weight46Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (156601227/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (17/20 : ℝ) (152527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight46Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (17/20:ℚ)) (RatInterval.point_contains (152527/150000:ℚ))
  have h0 : (((156601227/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight46Corner2.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (17/20:ℚ))
    (RatInterval.point (152527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight46Corner3 : MinorBoxPowers := ⟨⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(15474622142304,15483275613926),(15474622142304,15483275613926)⟩,⟨(10535765266125,10536469345768),(10535765266125,10536469345768)⟩,⟨(13691427943560,13706744829344),(13691427943560,13706744829344)⟩,⟨(109142504237224,109206085668525),(109222117970506,109285765198867)⟩⟩
private theorem minor310Cell6Weight46Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (156601227/1250000000 : ℝ)≤minorWeight p (23/20 : ℝ) (23/20 : ℝ) (152527/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight46Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (23/20:ℚ))
    (RatInterval.point_contains (23/20:ℚ)) (RatInterval.point_contains (152527/150000:ℚ))
  have h0 : (((156601227/1250000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight46Corner3.range
    (RatInterval.point (23/20:ℚ)) (RatInterval.point (23/20:ℚ))
    (RatInterval.point (152527/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight46 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/20:ℚ), (23/20:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(100127/150000:ℚ), (152527/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (156601227/1250000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(100127/150000:ℚ), (152527/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight46Corner0Sound p hp) (minor310Cell6Weight46Corner1Sound p hp) (minor310Cell6Weight46Corner2Sound p hp) (minor310Cell6Weight46Corner3Sound p hp)


private theorem minor310Cell6Weight47First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(17/10 : ℝ)^p) (72373/150000 : ℝ) := by
  let v0 : ℝ := (17/10 : ℝ)
  have h0 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v2 : ℝ := (72373/150000 : ℝ)
  have h2 : (⟨(72373/150000:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72373/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (32066986559/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(6558921655317/1250000000000:ℚ), (10516572538329/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) (right:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6558921655317/1250000000000:ℚ), (53609006261533/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5897782352461/1000000000000:ℚ), (6047095906301/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1023156504047/10000000000000:ℚ), (32066986559/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) (right:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4219497422689/10000000000000:ℚ), (2117960328249/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3421368929257/625000000000:ℚ), (56251461640321/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3421368929257/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight47Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((72373/150000 : ℝ)^p+(17/10 : ℝ)^p) (72373/150000 : ℝ) := by
  let v0 : ℝ := (72373/150000 : ℝ)
  have h0 : (⟨(72373/150000:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72373/150000:ℚ)
  let v2 : ℝ := (17/10 : ℝ)
  have h2 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(1023156504047/10000000000000:ℚ), (32066986559/312500000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) (right:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(6558921655317/1250000000000:ℚ), (10516572538329/2000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) (right:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(53494529746583/10000000000000:ℚ), (53609006261533/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(60127851435159/10000000000000:ℚ), (6047095906301/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(4219497422689/10000000000000:ℚ), (2117960328249/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(55891930778661/10000000000000:ℚ), (56251461640321/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (55891930778661/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight47Data : MinorBoxPowers := ⟨⟨(1023156504047,1026143569888),(1023156504047,1026143569888)⟩,⟨(1023156504047,1026143569888),(1023156504047,1026143569888)⟩,⟨(52471373242536,52582862691645),(52471373242536,52582862691645)⟩,⟨(1931714205439,1943009799744),(1931714205439,1943009799744)⟩,⟨(172705995032885,172825931400758),(173331562197236,173452085805594)⟩⟩

private theorem minor310Cell6Weight47 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p) : minorWeight p x y z≤(112503901/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(17/10 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight47First p hp y hy)
  have boundY : minorWeight p (72373/150000 : ℝ) y (17/10 : ℝ)≤minorWeight p (72373/150000 : ℝ) (72373/150000 : ℝ) (17/10 : ℝ) := by
    rw [minorWeight_swap p (72373/150000 : ℝ) y,minorWeight_swap p (72373/150000 : ℝ) (72373/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(72373/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight47Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight47Data) (by decide +kernel) hp
    (RatInterval.point_contains (72373/150000:ℚ)) (RatInterval.point_contains (72373/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ))
  have exactUpper : ((minor310Cell6Weight47Data.range (RatInterval.point (72373/150000:ℚ)) (RatInterval.point (72373/150000:ℚ)) (RatInterval.point (17/10:ℚ))).hi:ℝ)≤
      (((112503901/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem minor310Cell6Weight48First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (72373/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (72373/150000 : ℝ)
  have h2 : (⟨(72373/150000:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72373/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(6558921655317/1250000000000:ℚ), (67679115677047/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) (right:=powerIntervalFromScaled (23/10:ℚ) (134908017322243,135358231354094)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(6558921655317/1250000000000:ℚ), (8459889459631/625000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(5897782352461/1000000000000:ℚ), (152684084967421/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(1023156504047/10000000000000:ℚ), (32066986559/312500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) (right:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(4219497422689/10000000000000:ℚ), (2117960328249/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(3421368929257/625000000000:ℚ), (37116146886183/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (3421368929257/625000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight48Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((72373/150000 : ℝ)^p+(0 : ℝ)^p) (17/10 : ℝ)≤0 := by
  let v0 : ℝ := (72373/150000 : ℝ)
  have h0 : (⟨(72373/150000:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (72373/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (17/10 : ℝ)
  have h4 : (⟨(17/10:ℚ), (17/10:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (17/10:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(1023156504047/10000000000000:ℚ), (32066986559/312500000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) (right:=powerIntervalFromScaled (72373/150000:ℚ) (1023156504047,1026143569888)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(1023156504047/10000000000000:ℚ), (102614356989/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(287506977637/2500000000000:ℚ), (289372486709/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(6558921655317/1250000000000:ℚ), (10516572538329/2000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) (right:=powerIntervalFromScaled (17/10:ℚ) (52471373242536,52582862691645)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(108195971626109/5000000000000:ℚ), (217062057191111/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-215912029280563/10000000000000:ℚ), (-107617226652691/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-107617226652691/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight48Data : MinorBoxPowers := ⟨⟨(1023156504047,1026143569888),(1023156504047,1026143569888)⟩,⟨(52471373242536,52582862691645),(52471373242536,52582862691645)⟩,⟨(0,2),(0,2)⟩,⟨(7996829196892,8003170756268),(7996829196892,8003170756268)⟩,⟨(167295841504954,167410722457257),(167897694915144,168013136173377)⟩⟩

private theorem minor310Cell6Weight48 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(239192161/5000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (72373/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(17/10:ℚ), (23/10:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight48First p hp y hy)
  have boundY : minorWeight p (72373/150000 : ℝ) y (0 : ℝ)≤minorWeight p (72373/150000 : ℝ) (17/10 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (72373/150000 : ℝ) y,minorWeight_swap p (72373/150000 : ℝ) (17/10 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(17/10 : ℝ)) (by norm_num : 0≤(72373/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight48Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight48Data) (by decide +kernel) hp
    (RatInterval.point_contains (72373/150000:ℚ)) (RatInterval.point_contains (17/10:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight48Data.range (RatInterval.point (72373/150000:ℚ)) (RatInterval.point (17/10:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((239192161/5000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight49Corner0 : MinorBoxPowers := ⟨⟨(3036497331349,3041128918577),(3036497331349,3041128918577)⟩,⟨(3036497331349,3041128918577),(3036497331349,3041128918577)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(4233241456654,4246165281683),(4233241456654,4246165281683)⟩,⟨(161093612370174,161202750360195),(161611266475618,161720881590967)⟩⟩
private theorem minor310Cell6Weight49Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (127081219/5000000000 : ℝ)≤minorWeight p (102473/150000 : ℝ) (102473/150000 : ℝ) (244873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight49Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (102473/150000:ℚ))
    (RatInterval.point_contains (102473/150000:ℚ)) (RatInterval.point_contains (244873/150000:ℚ))
  have h0 : (((127081219/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight49Corner0.range
    (RatInterval.point (102473/150000:ℚ)) (RatInterval.point (102473/150000:ℚ))
    (RatInterval.point (244873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight49Corner1 : MinorBoxPowers := ⟨⟨(3036497331349,3041128918577),(3036497331349,3041128918577)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(11304241995506,11309174816970),(11304241995506,11309174816970)⟩,⟨(442902807435956,443312101397596),(444353471442742,444764460374221)⟩⟩
private theorem minor310Cell6Weight49Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (127081219/5000000000 : ℝ)≤minorWeight p (102473/150000 : ℝ) (244873/150000 : ℝ) (244873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight49Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (102473/150000:ℚ))
    (RatInterval.point_contains (244873/150000:ℚ)) (RatInterval.point_contains (244873/150000:ℚ))
  have h0 : (((127081219/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight49Corner1.range
    (RatInterval.point (102473/150000:ℚ)) (RatInterval.point (244873/150000:ℚ))
    (RatInterval.point (244873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight49Corner2 : MinorBoxPowers := ⟨⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(3036497331349,3041128918577),(3036497331349,3041128918577)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(11304241995506,11309174816970),(11304241995506,11309174816970)⟩,⟨(442902807435956,443312101397596),(444353471442742,444764460374221)⟩⟩
private theorem minor310Cell6Weight49Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (127081219/5000000000 : ℝ)≤minorWeight p (244873/150000 : ℝ) (102473/150000 : ℝ) (244873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight49Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (244873/150000:ℚ))
    (RatInterval.point_contains (102473/150000:ℚ)) (RatInterval.point_contains (244873/150000:ℚ))
  have h0 : (((127081219/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight49Corner2.range
    (RatInterval.point (244873/150000:ℚ)) (RatInterval.point (102473/150000:ℚ))
    (RatInterval.point (244873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight49Corner3 : MinorBoxPowers := ⟨⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(46231957721312,46322680565910),(46231957721312,46322680565910)⟩,⟨(30094421346307,30212648239018),(30094421346307,30212648239018)⟩,⟨(828990895368366,829883731390700),(831725512280088,832621961684141)⟩⟩
private theorem minor310Cell6Weight49Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (127081219/5000000000 : ℝ)≤minorWeight p (244873/150000 : ℝ) (244873/150000 : ℝ) (244873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight49Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (244873/150000:ℚ))
    (RatInterval.point_contains (244873/150000:ℚ)) (RatInterval.point_contains (244873/150000:ℚ))
  have h0 : (((127081219/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight49Corner3.range
    (RatInterval.point (244873/150000:ℚ)) (RatInterval.point (244873/150000:ℚ))
    (RatInterval.point (244873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight49 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(102473/150000:ℚ), (244873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(102473/150000:ℚ), (244873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(102473/150000:ℚ), (244873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (127081219/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(102473/150000:ℚ), (244873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight49Corner0Sound p hp) (minor310Cell6Weight49Corner1Sound p hp) (minor310Cell6Weight49Corner2Sound p hp) (minor310Cell6Weight49Corner3Sound p hp)


private def minor310Cell6Weight50Corner0 : MinorBoxPowers := ⟨⟨(2609524186453,2614011005673),(2609524186453,2614011005673)⟩,⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(5026507107135,5038782824347),(5026507107135,5038782824347)⟩,⟨(44786596864765,44802962100324),(44843437162955,44859837032271)⟩⟩
private theorem minor310Cell6Weight50Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (179530931/2000000000 : ℝ)≤minorWeight p (97627/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight50Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (97627/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((179530931/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight50Corner0.range
    (RatInterval.point (97627/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight50Corner1 : MinorBoxPowers := ⟨⟨(2609524186453,2614011005673),(2609524186453,2614011005673)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(7318458263224,7326564578740),(7318458263224,7326564578740)⟩,⟨(81392070514389,81433664185918),(81486996243588,81528661580600)⟩⟩
private theorem minor310Cell6Weight50Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (179530931/2000000000 : ℝ)≤minorWeight p (97627/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight50Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (97627/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((179530931/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight50Corner1.range
    (RatInterval.point (97627/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight50Corner2 : MinorBoxPowers := ⟨⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(8468585701145,8473578880601),(8468585701145,8473578880601)⟩,⟨(73885955373546,73921970388462),(73944136048008,73980193611841)⟩⟩
private theorem minor310Cell6Weight50Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (179530931/2000000000 : ℝ)≤minorWeight p (155027/150000 : ℝ) (167/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight50Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (155027/150000:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((179530931/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight50Corner2.range
    (RatInterval.point (155027/150000:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight50Corner3 : MinorBoxPowers := ⟨⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(12320876895463,12330031507248),(12320876895463,12330031507248)⟩,⟨(117340179293748,117410608261395),(117436474565630,117506984818684)⟩⟩
private theorem minor310Cell6Weight50Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (179530931/2000000000 : ℝ)≤minorWeight p (155027/150000 : ℝ) (233/200 : ℝ) (233/200 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight50Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (155027/150000:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (233/200:ℚ))
  have h0 : (((179530931/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight50Corner3.range
    (RatInterval.point (155027/150000:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (233/200:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight50 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(97627/150000:ℚ), (155027/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (179530931/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight50Corner0Sound p hp) (minor310Cell6Weight50Corner1Sound p hp) (minor310Cell6Weight50Corner2Sound p hp) (minor310Cell6Weight50Corner3Sound p hp)


private def minor310Cell6Weight51Corner0 : MinorBoxPowers := ⟨⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(6657707159109,6667318421332),(6657707159109,6667318421332)⟩,⟨(38942078728794,38954981012756),(38970249486097,38983167972675)⟩⟩
private theorem minor310Cell6Weight51Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1199601493/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (167/200 : ℝ) (155027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight51Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155027/150000:ℚ))
  have h0 : (((1199601493/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight51Corner0.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight51Corner1 : MinorBoxPowers := ⟨⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(9693441376726,9694511687401),(9693441376726,9694511687401)⟩,⟨(73885955373546,73921970388462),(73944136048008,73980193611841)⟩⟩
private theorem minor310Cell6Weight51Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1199601493/10000000000 : ℝ)≤minorWeight p (167/200 : ℝ) (233/200 : ℝ) (155027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight51Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (167/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155027/150000:ℚ))
  have h0 : (((1199601493/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight51Corner1.range
    (RatInterval.point (167/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight51Corner2 : MinorBoxPowers := ⟨⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(5688991636622,5693096553639),(5688991636622,5693096553639)⟩,⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(9693441376726,9694511687401),(9693441376726,9694511687401)⟩,⟨(73885955373546,73921970388462),(73944136048008,73980193611841)⟩⟩
private theorem minor310Cell6Weight51Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1199601493/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (167/200 : ℝ) (155027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight51Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (167/200:ℚ)) (RatInterval.point_contains (155027/150000:ℚ))
  have h0 : (((1199601493/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight51Corner2.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (167/200:ℚ))
    (RatInterval.point (155027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight51Corner3 : MinorBoxPowers := ⟨⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(16113956645053,16123803416269),(16113956645053,16123803416269)⟩,⟨(11084687293002,11086148971949),(11084687293002,11086148971949)⟩,⟨(14096155443311,14113388209854),(14096155443311,14113388209854)⟩,⟨(117340179293748,117410608261395),(117436474565630,117506984818684)⟩⟩
private theorem minor310Cell6Weight51Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (1199601493/10000000000 : ℝ)≤minorWeight p (233/200 : ℝ) (233/200 : ℝ) (155027/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight51Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (233/200:ℚ))
    (RatInterval.point_contains (233/200:ℚ)) (RatInterval.point_contains (155027/150000:ℚ))
  have h0 : (((1199601493/10000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight51Corner3.range
    (RatInterval.point (233/200:ℚ)) (RatInterval.point (233/200:ℚ))
    (RatInterval.point (155027/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight51 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/200:ℚ), (233/200:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(97627/150000:ℚ), (155027/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (1199601493/10000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(97627/150000:ℚ), (155027/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight51Corner0Sound p hp) (minor310Cell6Weight51Corner1Sound p hp) (minor310Cell6Weight51Corner2Sound p hp) (minor310Cell6Weight51Corner3Sound p hp)


private theorem minor310Cell6Weight52First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(167/100 : ℝ)^p) (77123/150000 : ℝ) := by
  let v0 : ℝ := (167/100 : ℝ)
  have h0 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v2 : ℝ := (77123/150000 : ℝ)
  have h2 : (⟨(77123/150000:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77123/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (625782567647/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(24816255977443/5000000000000:ℚ), (3108401709217/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) (right:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24816255977443/5000000000000:ℚ), (25492996241383/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55786943437291/10000000000000:ℚ), (57512199520561/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62411961441/500000000000:ℚ), (625782567647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) (right:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5147738579653/10000000000000:ℚ), (2583230439247/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50620482558797/10000000000000:ℚ), (13091115235227/2500000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50620482558797/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight52Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((77123/150000 : ℝ)^p+(167/100 : ℝ)^p) (77123/150000 : ℝ) := by
  let v0 : ℝ := (77123/150000 : ℝ)
  have h0 : (⟨(77123/150000:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77123/150000:ℚ)
  let v2 : ℝ := (167/100 : ℝ)
  have h2 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(62411961441/500000000000:ℚ), (625782567647/5000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) (right:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(24816255977443/5000000000000:ℚ), (3108401709217/625000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) (right:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(25440375591853/5000000000000:ℚ), (25492996241383/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(11437992866097/2000000000000:ℚ), (57512199520561/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(5147738579653/10000000000000:ℚ), (2583230439247/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(52023503451991/10000000000000:ℚ), (13091115235227/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (52023503451991/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight52Data : MinorBoxPowers := ⟨⟨(1248239228820,1251565135294),(1248239228820,1251565135294)⟩,⟨(1248239228820,1251565135294),(1248239228820,1251565135294)⟩,⟨(49632511954886,49734427347472),(49632511954886,49734427347472)⟩,⟨(2229590120749,2241487339068),(2229590120749,2241487339068)⟩,⟨(160184243695388,160292544497225),(160745071122921,160853888088551)⟩⟩

private theorem minor310Cell6Weight52 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p) : minorWeight p x y z≤(8745739/625000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(167/100 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight52First p hp y hy)
  have boundY : minorWeight p (77123/150000 : ℝ) y (167/100 : ℝ)≤minorWeight p (77123/150000 : ℝ) (77123/150000 : ℝ) (167/100 : ℝ) := by
    rw [minorWeight_swap p (77123/150000 : ℝ) y,minorWeight_swap p (77123/150000 : ℝ) (77123/150000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(77123/150000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight52Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight52Data) (by decide +kernel) hp
    (RatInterval.point_contains (77123/150000:ℚ)) (RatInterval.point_contains (77123/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ))
  have exactUpper : ((minor310Cell6Weight52Data.range (RatInterval.point (77123/150000:ℚ)) (RatInterval.point (77123/150000:ℚ)) (RatInterval.point (167/100:ℚ))).hi:ℝ)≤
      (((8745739/625000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight53First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (77123/150000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (77123/150000 : ℝ)
  have h2 : (⟨(77123/150000:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77123/150000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(24816255977443/5000000000000:ℚ), (281915735087/20000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) (right:=powerIntervalFromScaled (233/100:ℚ) (140481746320499,140957867543500)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(24816255977443/5000000000000:ℚ), (70478933771751/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(55786943437291/10000000000000:ℚ), (159000474589071/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(62411961441/500000000000:ℚ), (625782567647/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) (right:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(5147738579653/10000000000000:ℚ), (2583230439247/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(50620482558797/10000000000000:ℚ), (76926368004709/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (50620482558797/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight53Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((77123/150000 : ℝ)^p+(0 : ℝ)^p) (167/100 : ℝ)≤0 := by
  let v0 : ℝ := (77123/150000 : ℝ)
  have h0 : (⟨(77123/150000:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77123/150000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (167/100 : ℝ)
  have h4 : (⟨(167/100:ℚ), (167/100:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (167/100:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(62411961441/500000000000:ℚ), (625782567647/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) (right:=powerIntervalFromScaled (77123/150000:ℚ) (1248239228820,1251565135294)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(62411961441/500000000000:ℚ), (19555705239/156250000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1403020893193/10000000000000:ℚ), (705882736307/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(24816255977443/5000000000000:ℚ), (3108401709217/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) (right:=powerIntervalFromScaled (167/100:ℚ) (49632511954886,49734427347472)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(204684479301949/10000000000000:ℚ), (41060743218073/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-50975173799293/2500000000000:ℚ), (-40654542765867/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-40654542765867/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight53Data : MinorBoxPowers := ⟨⟨(1248239228820,1251565135294),(1248239228820,1251565135294)⟩,⟨(49632511954886,49734427347472),(49632511954886,49734427347472)⟩,⟨(0,2),(0,2)⟩,⟨(8420477023067,8425612051749),(8420477023067,8425612051749)⟩,⟨(153793340430884,153895793534514),(154328099569739,154431039533187)⟩⟩

private theorem minor310Cell6Weight53 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(109570571/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (77123/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(167/100:ℚ), (233/100:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight53First p hp y hy)
  have boundY : minorWeight p (77123/150000 : ℝ) y (0 : ℝ)≤minorWeight p (77123/150000 : ℝ) (167/100 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (77123/150000 : ℝ) y,minorWeight_swap p (77123/150000 : ℝ) (167/100 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(167/100 : ℝ)) (by norm_num : 0≤(77123/150000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight53Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight53Data) (by decide +kernel) hp
    (RatInterval.point_contains (77123/150000:ℚ)) (RatInterval.point_contains (167/100:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight53Data.range (RatInterval.point (77123/150000:ℚ)) (RatInterval.point (167/100:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((109570571/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight54Corner0 : MinorBoxPowers := ⟨⟨(2433621103340,2438023039987),(2433621103340,2438023039987)⟩,⟨(2433621103340,2438023039987),(2433621103340,2438023039987)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(3608682588016,3621749173178),(3608682588016,3621749173178)⟩,⟨(177182796750363,177306947695146),(177793961288621,177918689755500)⟩⟩
private theorem minor310Cell6Weight54Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (50706907/2500000000 : ℝ)≤minorWeight p (95473/150000 : ℝ) (95473/150000 : ℝ) (251873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight54Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (95473/150000:ℚ))
    (RatInterval.point_contains (95473/150000:ℚ)) (RatInterval.point_contains (251873/150000:ℚ))
  have h0 : (((50706907/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight54Corner0.range
    (RatInterval.point (95473/150000:ℚ)) (RatInterval.point (95473/150000:ℚ))
    (RatInterval.point (251873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight54Corner1 : MinorBoxPowers := ⟨⟨(2433621103340,2438023039987),(2433621103340,2438023039987)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(10776078462022,10778945189149),(10776078462022,10778945189149)⟩,⟨(506231069460048,506715386833238),(507991849872783,508478282009259)⟩⟩
private theorem minor310Cell6Weight54Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (50706907/2500000000 : ℝ)≤minorWeight p (95473/150000 : ℝ) (251873/150000 : ℝ) (251873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight54Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (95473/150000:ℚ))
    (RatInterval.point_contains (251873/150000:ℚ)) (RatInterval.point_contains (251873/150000:ℚ))
  have h0 : (((50706907/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight54Corner1.range
    (RatInterval.point (95473/150000:ℚ)) (RatInterval.point (251873/150000:ℚ))
    (RatInterval.point (251873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight54Corner2 : MinorBoxPowers := ⟨⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(2433621103340,2438023039987),(2433621103340,2438023039987)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(10776078462022,10778945189149),(10776078462022,10778945189149)⟩,⟨(506231069460048,506715386833238),(507991849872783,508478282009259)⟩⟩
private theorem minor310Cell6Weight54Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (50706907/2500000000 : ℝ)≤minorWeight p (251873/150000 : ℝ) (95473/150000 : ℝ) (251873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight54Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (251873/150000:ℚ))
    (RatInterval.point_contains (95473/150000:ℚ)) (RatInterval.point_contains (251873/150000:ℚ))
  have h0 : (((50706907/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight54Corner2.range
    (RatInterval.point (251873/150000:ℚ)) (RatInterval.point (95473/150000:ℚ))
    (RatInterval.point (251873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight54Corner3 : MinorBoxPowers := ⟨⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(50487314663339,50592091455583),(50487314663339,50592091455583)⟩,⟨(32062923594959,32196142652293),(32062923594959,32196142652293)⟩,⟨(961145247717352,962215096094358),(964498458615919,965572858850581)⟩⟩
private theorem minor310Cell6Weight54Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (50706907/2500000000 : ℝ)≤minorWeight p (251873/150000 : ℝ) (251873/150000 : ℝ) (251873/150000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight54Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (251873/150000:ℚ))
    (RatInterval.point_contains (251873/150000:ℚ)) (RatInterval.point_contains (251873/150000:ℚ))
  have h0 : (((50706907/2500000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight54Corner3.range
    (RatInterval.point (251873/150000:ℚ)) (RatInterval.point (251873/150000:ℚ))
    (RatInterval.point (251873/150000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight54 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(95473/150000:ℚ), (251873/150000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(95473/150000:ℚ), (251873/150000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(95473/150000:ℚ), (251873/150000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (50706907/2500000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(95473/150000:ℚ), (251873/150000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight54Corner0Sound p hp) (minor310Cell6Weight54Corner1Sound p hp) (minor310Cell6Weight54Corner2Sound p hp) (minor310Cell6Weight54Corner3Sound p hp)


private def minor310Cell6Weight55Corner0 : MinorBoxPowers := ⟨⟨(2406139652938,2410526887912),(2406139652938,2410526887912)⟩,⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(4782751014221,4795276641946),(4782751014221,4795276641946)⟩,⟨(45219123057107,45235752278916),(45280284806533,45296951439180)⟩⟩
private theorem minor310Cell6Weight55Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (419470327/5000000000 : ℝ)≤minorWeight p (31709/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight55Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (31709/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((419470327/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight55Corner0.range
    (RatInterval.point (31709/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight55Corner1 : MinorBoxPowers := ⟨⟨(2406139652938,2410526887912),(2406139652938,2410526887912)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(7210720323097,7219086955724),(7210720323097,7219086955724)⟩,⟨(85798588540518,85843536923413),(85905272479581,85950302777633)⟩⟩
private theorem minor310Cell6Weight55Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (419470327/5000000000 : ℝ)≤minorWeight p (31709/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight55Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (31709/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((419470327/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight55Corner1.range
    (RatInterval.point (31709/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight55Corner2 : MinorBoxPowers := ⟨⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(8448264994163,8453318207750),(8448264994163,8453318207750)⟩,⟨(77358371979844,77396945715200),(77426277665061,77464901822688)⟩⟩
private theorem minor310Cell6Weight55Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (419470327/5000000000 : ℝ)≤minorWeight p (52509/50000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight55Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (52509/50000:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((419470327/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight55Corner2.range
    (RatInterval.point (52509/50000:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight55Corner3 : MinorBoxPowers := ⟨⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(12726114416911,12737036886764),(12726114416911,12737036886764)⟩,⟨(126032062025660,126109903813063),(126146840234762,126224780911033)⟩⟩
private theorem minor310Cell6Weight55Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (419470327/5000000000 : ℝ)≤minorWeight p (52509/50000 : ℝ) (59/50 : ℝ) (59/50 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight55Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (52509/50000:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (59/50:ℚ))
  have h0 : (((419470327/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight55Corner3.range
    (RatInterval.point (52509/50000:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (59/50:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight55 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(31709/50000:ℚ), (52509/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (419470327/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight55Corner0Sound p hp) (minor310Cell6Weight55Corner1Sound p hp) (minor310Cell6Weight55Corner2Sound p hp) (minor310Cell6Weight55Corner3Sound p hp)


private def minor310Cell6Weight56Corner0 : MinorBoxPowers := ⟨⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(6390929856378,6401084203041),(6390929856378,6401084203041)⟩,⟨(38769939549105,38782742934040),(38801398978222,38814220423634)⟩⟩
private theorem minor310Cell6Weight56Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (574666831/5000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (41/50 : ℝ) (52509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight56Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52509/50000:ℚ))
  have h0 : (((574666831/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight56Corner0.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight56Corner1 : MinorBoxPowers := ⟨⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(9635293090075,9636562585035),(9635293090075,9636562585035)⟩,⟨(77358371979844,77396945715200),(77426277665061,77464901822688)⟩⟩
private theorem minor310Cell6Weight56Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (574666831/5000000000 : ℝ)≤minorWeight p (41/50 : ℝ) (59/50 : ℝ) (52509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight56Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (41/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52509/50000:ℚ))
  have h0 : (((574666831/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight56Corner1.range
    (RatInterval.point (41/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight56Corner2 : MinorBoxPowers := ⟨⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(5375386920679,5379655617034),(5375386920679,5379655617034)⟩,⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(9635293090075,9636562585035),(9635293090075,9636562585035)⟩,⟨(77358371979844,77396945715200),(77426277665061,77464901822688)⟩⟩
private theorem minor310Cell6Weight56Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (574666831/5000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (41/50 : ℝ) (52509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight56Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (41/50:ℚ)) (RatInterval.point_contains (52509/50000:ℚ))
  have h0 : (((574666831/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight56Corner2.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (41/50:ℚ))
    (RatInterval.point (52509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight56Corner3 : MinorBoxPowers := ⟨⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(16771016677902,16782123735889),(16771016677902,16782123735889)⟩,⟨(11652736706083,11655019075086),(11652736706083,11655019075086)⟩,⟨(14507438975909,14526661224269),(14507438975909,14526661224269)⟩,⟨(126032062025660,126109903813063),(126146840234762,126224780911033)⟩⟩
private theorem minor310Cell6Weight56Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (574666831/5000000000 : ℝ)≤minorWeight p (59/50 : ℝ) (59/50 : ℝ) (52509/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight56Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (59/50:ℚ))
    (RatInterval.point_contains (59/50:ℚ)) (RatInterval.point_contains (52509/50000:ℚ))
  have h0 : (((574666831/5000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight56Corner3.range
    (RatInterval.point (59/50:ℚ)) (RatInterval.point (59/50:ℚ))
    (RatInterval.point (52509/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight56 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/50:ℚ), (59/50:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(31709/50000:ℚ), (52509/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (574666831/5000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(31709/50000:ℚ), (52509/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight56Corner0Sound p hp) (minor310Cell6Weight56Corner1Sound p hp) (minor310Cell6Weight56Corner2Sound p hp) (minor310Cell6Weight56Corner3Sound p hp)


private theorem minor310Cell6Weight57First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(41/25 : ℝ)^p) (27291/50000 : ℝ) := by
  let v0 : ℝ := (41/25 : ℝ)
  have h0 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v2 : ℝ := (27291/50000 : ℝ)
  have h2 : (⟨(27291/50000:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27291/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(0:ℚ), (377122526881/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(23449964286563/5000000000000:ℚ), (23496412663899/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) (right:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23449964286563/5000000000000:ℚ), (24250657717661/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(52715519716193/10000000000000:ℚ), (13677370952761/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(752420584933/5000000000000:ℚ), (377122526881/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) (right:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6205964984527/10000000000000:ℚ), (311352358193/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46488472552333/10000000000000:ℚ), (48503518826517/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46488472552333/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight57Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : 0≤minorWeightSignal p ((27291/50000 : ℝ)^p+(41/25 : ℝ)^p) (27291/50000 : ℝ) := by
  let v0 : ℝ := (27291/50000 : ℝ)
  have h0 : (⟨(27291/50000:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27291/50000:ℚ)
  let v2 : ℝ := (41/25 : ℝ)
  have h2 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := v0 ^ p
  have h12 : (⟨(752420584933/5000000000000:ℚ), (377122526881/2500000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) (right:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v2 ^ p
  have h14 : (⟨(23449964286563/5000000000000:ℚ), (23496412663899/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) (right:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(3025298108937/625000000000:ℚ), (24250657717661/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(54406961191123/10000000000000:ℚ), (13677370952761/2500000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 * v12
  have h20 : (⟨(6205964984527/10000000000000:ℚ), (311352358193/500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v18 - v20
  have h22 : (⟨(48179914027263/10000000000000:ℚ), (48503518826517/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h20) (by decide +kernel) (by decide +kernel)
  have h22Lo : (48179914027263/10000000000000 : ℝ)≤v22 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h22.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22] at h22Lo
  unfold minorWeightSignal
  nlinarith only [h22Lo]

private def minor310Cell6Weight57Data : MinorBoxPowers := ⟨⟨(1504841169866,1508490107524),(1504841169866,1508490107524)⟩,⟨(1504841169866,1508490107524),(1504841169866,1508490107524)⟩,⟨(46899928573126,46992825327798),(46899928573126,46992825327798)⟩,⟨(2551429356280,2563817765489),(2551429356280,2563817765489)⟩,⟨(148894245203057,148992259343156),(149396723371096,149495191007908)⟩⟩

private theorem minor310Cell6Weight57 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p) : minorWeight p x y z≤(172190521/10000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(41/25 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight57First p hp y hy)
  have boundY : minorWeight p (27291/50000 : ℝ) y (41/25 : ℝ)≤minorWeight p (27291/50000 : ℝ) (27291/50000 : ℝ) (41/25 : ℝ) := by
    rw [minorWeight_swap p (27291/50000 : ℝ) y,minorWeight_swap p (27291/50000 : ℝ) (27291/50000 : ℝ)]
    exact minorWeight_upper_active_increasing' hp₂ y0 (by norm_num : 0≤(27291/50000 : ℝ)) unused0 (by simpa using hy.2) (minor310Cell6Weight57Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight57Data) (by decide +kernel) hp
    (RatInterval.point_contains (27291/50000:ℚ)) (RatInterval.point_contains (27291/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ))
  have exactUpper : ((minor310Cell6Weight57Data.range (RatInterval.point (27291/50000:ℚ)) (RatInterval.point (27291/50000:ℚ)) (RatInterval.point (41/25:ℚ))).hi:ℝ)≤
      (((172190521/10000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private theorem minor310Cell6Weight58First (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) (y : ℝ) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) : 0≤minorWeightSignal p (y^p+(0 : ℝ)^p) (27291/50000 : ℝ) := by
  let v0 : ℝ := (0 : ℝ)
  have h0 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v2 : ℝ := (27291/50000 : ℝ)
  have h2 : (⟨(27291/50000:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27291/50000:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := p - v4
  have h6 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v6 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h4) (by decide +kernel) (by decide +kernel)
  let v8 : ℝ := (1 : ℝ)
  have h8 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v10 : ℝ := p + v8
  have h10 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v10 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h8) (by decide +kernel) (by decide +kernel)
  let v12 : ℝ := y ^ p
  have h12 : (⟨(23449964286563/5000000000000:ℚ), (146713049867329/10000000000000:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) (right:=powerIntervalFromScaled (59/25:ℚ) (146210006789685,146713049867329)) hy hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v12 + v14
  have h16 : (⟨(23449964286563/5000000000000:ℚ), (146713049867331/10000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_add h12 h14) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v6 * v16
  have h18 : (⟨(52715519716193/10000000000000:ℚ), (3309846405007/200000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h6 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v2 ^ p
  have h20 : (⟨(752420584933/5000000000000:ℚ), (377122526881/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) (right:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v10 * v20
  have h22 : (⟨(6205964984527/10000000000000:ℚ), (311352358193/500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h10 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v18 - v22
  have h24 : (⟨(46488472552333/10000000000000:ℚ), (159286355265823/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h22) (by decide +kernel) (by decide +kernel)
  have h24Lo : (46488472552333/10000000000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24] at h24Lo
  unfold minorWeightSignal
  nlinarith only [h24Lo]

private theorem minor310Cell6Weight58Second (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) : minorWeightSignal p ((27291/50000 : ℝ)^p+(0 : ℝ)^p) (41/25 : ℝ)≤0 := by
  let v0 : ℝ := (27291/50000 : ℝ)
  have h0 : (⟨(27291/50000:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (27291/50000:ℚ)
  let v2 : ℝ := (0 : ℝ)
  have h2 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v4 : ℝ := (41/25 : ℝ)
  have h4 : (⟨(41/25:ℚ), (41/25:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (41/25:ℚ)
  let v6 : ℝ := (2 : ℝ)
  have h6 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v8 : ℝ := p - v6
  have h8 : (⟨(281/250:ℚ), (141/125:ℚ)⟩ : RatInterval).Contains v8 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hp h6) (by decide +kernel) (by decide +kernel)
  let v10 : ℝ := (1 : ℝ)
  have h10 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v12 : ℝ := p + v10
  have h12 : (⟨(1031/250:ℚ), (516/125:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_add hp h10) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := v0 ^ p
  have h14 : (⟨(752420584933/5000000000000:ℚ), (377122526881/2500000000000:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) (right:=powerIntervalFromScaled (27291/50000:ℚ) (1504841169866,1508490107524)) h0 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := v2 ^ p
  have h16 : (⟨(0:ℚ), (1/5000000000000:ℚ)⟩ : RatInterval).Contains v16 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (0:ℚ) (0,2)) (right:=powerIntervalFromScaled (0:ℚ) (0,2)) h2 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v18 : ℝ := v14 + v16
  have h18 : (⟨(752420584933/5000000000000:ℚ), (754245053763/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_add h14 h16) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v8 * v18
  have h20 : (⟨(1691441474929/10000000000000:ℚ), (170157684129/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h8 h18) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ p
  have h22 : (⟨(23449964286563/5000000000000:ℚ), (23496412663899/5000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) (right:=powerIntervalFromScaled (41/25:ℚ) (46899928573126,46992825327798)) h4 hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v12 * v22
  have h24 : (⟨(193415305435571/10000000000000:ℚ), (193986382953151/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h12 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v20 - v24
  have h26 : (⟨(-96147470739111/5000000000000:ℚ), (-191713728594281/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h20 h24) (by decide +kernel) (by decide +kernel)
  have h26Hi : v26≤(-191713728594281/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h26.2
  dsimp only [v0,v2,v4,v6,v8,v10,v12,v14,v16,v18,v20,v22,v24,v26] at h26Hi
  unfold minorWeightSignal
  nlinarith only [h26Hi]

private def minor310Cell6Weight58Data : MinorBoxPowers := ⟨⟨(1504841169866,1508490107524),(1504841169866,1508490107524)⟩,⟨(46899928573126,46992825327798),(46899928573126,46992825327798)⟩,⟨(0,2),(0,2)⟩,⟨(8825425123478,8829336351721),(8825425123478,8829336351721)⟩,⟨(141430133524809,141521460632175),(141904335986162,141996085121561)⟩⟩

private theorem minor310Cell6Weight58 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+(0 : ℝ)^p) : minorWeight p x y z≤(124857923/2000000000 : ℝ) := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  have x0 : 0≤x := (by norm_num : 0≤((⟨(0:ℚ), (27291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hx.1
  have y0 : 0≤y := (by norm_num : 0≤((⟨(41/25:ℚ), (59/25:ℚ)⟩ : RatInterval).lo:ℝ)).trans hy.1
  have unused0 : 0≤(0 : ℝ) := by norm_num
  have unusedCoord := minorWeight_unused_anti hp₂ x0 y0 unused0 (by simpa using hz.1) mass
  have boundX := minorWeight_upper_active_increasing' hp₂ x0 y0 unused0 (by simpa using hx.2) (minor310Cell6Weight58First p hp y hy)
  have boundY : minorWeight p (27291/50000 : ℝ) y (0 : ℝ)≤minorWeight p (27291/50000 : ℝ) (41/25 : ℝ) (0 : ℝ) := by
    rw [minorWeight_swap p (27291/50000 : ℝ) y,minorWeight_swap p (27291/50000 : ℝ) (41/25 : ℝ)]
    exact minorWeight_upper_active_decreasing' hp₂ (by norm_num : 0≤(41/25 : ℝ)) (by norm_num : 0≤(27291/50000 : ℝ)) unused0 (by simpa using hy.1) (minor310Cell6Weight58Second p hp)
  have full := MinorBoxPowers.sound (M := minor310Cell6Weight58Data) (by decide +kernel) hp
    (RatInterval.point_contains (27291/50000:ℚ)) (RatInterval.point_contains (41/25:ℚ)) (RatInterval.point_contains (0:ℚ))
  have exactUpper : ((minor310Cell6Weight58Data.range (RatInterval.point (27291/50000:ℚ)) (RatInterval.point (41/25:ℚ)) (RatInterval.point (0:ℚ))).hi:ℝ)≤
      (((124857923/2000000000:ℚ):ℚ):ℝ) := by exact_mod_cast (by decide +kernel)
  exact unusedCoord.trans (boundX.trans (boundY.trans ((by simpa using full.2.trans exactUpper))))


private def minor310Cell6Weight59Corner0 : MinorBoxPowers := ⟨⟨(1917832083789,1921886347851),(1917832083789,1921886347851)⟩,⟨(1917832083789,1921886347851),(1917832083789,1921886347851)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(3039087332155,3051950070370),(3039087332155,3051950070370)⟩,⟨(196306704262056,196449161497084),(197026328714654,197169483970227)⟩⟩
private theorem minor310Cell6Weight59Corner0Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (30827157/2000000000 : ℝ)≤minorWeight p (29491/50000 : ℝ) (29491/50000 : ℝ) (86291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight59Corner0)
    (by decide +kernel) hp (RatInterval.point_contains (29491/50000:ℚ))
    (RatInterval.point_contains (29491/50000:ℚ)) (RatInterval.point_contains (86291/50000:ℚ))
  have h0 : (((30827157/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight59Corner0.range
    (RatInterval.point (29491/50000:ℚ)) (RatInterval.point (29491/50000:ℚ))
    (RatInterval.point (86291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight59Corner1 : MinorBoxPowers := ⟨⟨(1917832083789,1921886347851),(1917832083789,1921886347851)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(10201678936417,10202403870078),(10201678936417,10202403870078)⟩,⟨(578178490026865,578750380557280),(580301315274625,580875824270498)⟩⟩
private theorem minor310Cell6Weight59Corner1Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (30827157/2000000000 : ℝ)≤minorWeight p (29491/50000 : ℝ) (86291/50000 : ℝ) (86291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight59Corner1)
    (by decide +kernel) hp (RatInterval.point_contains (29491/50000:ℚ))
    (RatInterval.point_contains (86291/50000:ℚ)) (RatInterval.point_contains (86291/50000:ℚ))
  have h0 : (((30827157/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight59Corner1.range
    (RatInterval.point (29491/50000:ℚ)) (RatInterval.point (86291/50000:ℚ))
    (RatInterval.point (86291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight59Corner2 : MinorBoxPowers := ⟨⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(1917832083789,1921886347851),(1917832083789,1921886347851)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(10201678936417,10202403870078),(10201678936417,10202403870078)⟩,⟨(578178490026865,578750380557280),(580301315274625,580875824270498)⟩⟩
private theorem minor310Cell6Weight59Corner2Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (30827157/2000000000 : ℝ)≤minorWeight p (86291/50000 : ℝ) (29491/50000 : ℝ) (86291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight59Corner2)
    (by decide +kernel) hp (RatInterval.point_contains (86291/50000:ℚ))
    (RatInterval.point_contains (29491/50000:ℚ)) (RatInterval.point_contains (86291/50000:ℚ))
  have h0 : (((30827157/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight59Corner2.range
    (RatInterval.point (86291/50000:ℚ)) (RatInterval.point (29491/50000:ℚ))
    (RatInterval.point (86291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private def minor310Cell6Weight59Corner3 : MinorBoxPowers := ⟨⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(55001424106114,55121612847460),(55001424106114,55121612847460)⟩,⟨(34100902938172,34250099899000),(34100902938172,34250099899000)⟩,⟨(1109857462254281,1111131791288378),(1113934664762083,1115214671657677)⟩⟩
private theorem minor310Cell6Weight59Corner3Sound (p : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p) :
    (30827157/2000000000 : ℝ)≤minorWeight p (86291/50000 : ℝ) (86291/50000 : ℝ) (86291/50000 : ℝ) := by
  have H := MinorBoxPowers.sound (M := minor310Cell6Weight59Corner3)
    (by decide +kernel) hp (RatInterval.point_contains (86291/50000:ℚ))
    (RatInterval.point_contains (86291/50000:ℚ)) (RatInterval.point_contains (86291/50000:ℚ))
  have h0 : (((30827157/2000000000:ℚ):ℚ):ℝ)≤(minor310Cell6Weight59Corner3.range
    (RatInterval.point (86291/50000:ℚ)) (RatInterval.point (86291/50000:ℚ))
    (RatInterval.point (86291/50000:ℚ))).lo := by exact_mod_cast (by decide +kernel)
  simpa using h0.trans H.1

private theorem minor310Cell6Weight59 (p x y z : ℝ) (hp : (⟨(781/250:ℚ), (391/125:ℚ)⟩ : RatInterval).Contains p)
    (hx : (⟨(29491/50000:ℚ), (86291/50000:ℚ)⟩ : RatInterval).Contains x) (hy : (⟨(29491/50000:ℚ), (86291/50000:ℚ)⟩ : RatInterval).Contains y) (hz : (⟨(29491/50000:ℚ), (86291/50000:ℚ)⟩ : RatInterval).Contains z)
    (mass : 0<x^p+y^p+z^p) : (30827157/2000000000 : ℝ)≤minorWeight p x y z := by
  have hp₂ : 2<p := (show (2:ℝ)<(781/250 : ℝ) by norm_num).trans_le (by simpa using hp.1)
  exact minorWeight_lower_corners hp₂ (by norm_num)
    (by simpa using hx.1) (by simpa using hx.2) (by norm_num)
    (by simpa using hy.1) (by simpa using hy.2)
    ((by norm_num : 0≤((⟨(29491/50000:ℚ), (86291/50000:ℚ)⟩ : RatInterval).lo:ℝ)).trans hz.1)
    (by simpa using hz.2) (by norm_num) mass
    (minor310Cell6Weight59Corner0Sound p hp) (minor310Cell6Weight59Corner1Sound p hp) (minor310Cell6Weight59Corner2Sound p hp) (minor310Cell6Weight59Corner3Sound p hp)


end HlawkaSchatten.MiddlePrimal

end

theorem solution : (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((122627/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((130027/150000 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((197/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (319173479/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((197/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((203/200 : ℚ) : ℝ))) (hy : (((197/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/200 : ℚ) : ℝ))) (hz : (((122627/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((130027/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1906513449/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((17723/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29623/150000 : ℚ) : ℝ))) (hy : (((17723/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((29623/150000 : ℚ) : ℝ))) (hz : (((197/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((203/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(197/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(7411617/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((17723/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((29623/150000 : ℚ) : ℝ))) (hy : (((197/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((203/100 : ℚ) : ℝ))) (hz : (((17723/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((29623/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17723/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(19686881/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((165473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((181873/150000 : ℚ) : ℝ))) (hy : (((165473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((181873/150000 : ℚ) : ℝ))) (hz : (((165473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((181873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (442139723/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((120127/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((132527/150000 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((97/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (152279963/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((97/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((103/100 : ℚ) : ℝ))) (hy : (((97/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/100 : ℚ) : ℝ))) (hz : (((120127/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((132527/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (226803797/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((12973/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34373/150000 : ℚ) : ℝ))) (hy : (((12973/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((34373/150000 : ℚ) : ℝ))) (hz : (((97/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((103/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(97/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11203357/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((12973/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((34373/150000 : ℚ) : ℝ))) (hy : (((97/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((103/50 : ℚ) : ℝ))) (hz : (((12973/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((34373/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(12973/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(1548237/125000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((158473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((188873/150000 : ℚ) : ℝ))) (hy : (((158473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((188873/150000 : ℚ) : ℝ))) (hz : (((158473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((188873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (789320483/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((39209/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((45009/50000 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((191/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1448020141/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((191/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209/200 : ℚ) : ℝ))) (hy : (((191/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/200 : ℚ) : ℝ))) (hz : (((39209/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((45009/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (43202771/250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((2741/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13041/50000 : ℚ) : ℝ))) (hy : (((2741/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((13041/50000 : ℚ) : ℝ))) (hz : (((191/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(191/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(16225191/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((2741/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((13041/50000 : ℚ) : ℝ))) (hy : (((191/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209/100 : ℚ) : ℝ))) (hz : (((2741/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((13041/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(2741/50000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(19074031/1250000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((50491/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((65291/50000 : ℚ) : ℝ))) (hy : (((50491/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((65291/50000 : ℚ) : ℝ))) (hz : (((50491/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((65291/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (88434731/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((115127/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((137527/150000 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((47/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (686827419/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((47/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((53/50 : ℚ) : ℝ))) (hy : (((47/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/50 : ℚ) : ℝ))) (hz : (((115127/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((137527/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1647115919/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((3473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43873/150000 : ℚ) : ℝ))) (hy : (((3473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43873/150000 : ℚ) : ℝ))) (hz : (((47/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((53/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(47/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(11367573/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((3473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43873/150000 : ℚ) : ℝ))) (hy : (((47/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((53/25 : ℚ) : ℝ))) (hz : (((3473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(3473/150000 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(184972903/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((144473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((202873/150000 : ℚ) : ℝ))) (hy : (((144473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((202873/150000 : ℚ) : ℝ))) (hz : (((144473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((202873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (636563627/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((112627/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((140027/150000 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((37/40 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/40 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (325048103/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((37/40 : ℚ) : ℝ) ≤ x ∧ x ≤ ((43/40 : ℚ) : ℝ))) (hy : (((37/40 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/40 : ℚ) : ℝ))) (hz : (((112627/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((140027/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (785522891/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((48623/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((48623/150000 : ℚ) : ℝ))) (hz : (((37/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((43/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(37/20 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(31029921/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((48623/150000 : ℚ) : ℝ))) (hy : (((37/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((43/20 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((48623/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(221373691/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((137473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((209873/150000 : ℚ) : ℝ))) (hy : (((137473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((209873/150000 : ℚ) : ℝ))) (hz : (((137473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((209873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (572352143/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((36709/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((47509/50000 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((91/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (614027551/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((91/100 : ℚ) : ℝ) ≤ x ∧ x ≤ ((109/100 : ℚ) : ℝ))) (hy : (((91/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/100 : ℚ) : ℝ))) (hz : (((36709/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((47509/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1499535727/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17791/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((17791/50000 : ℚ) : ℝ))) (hz : (((91/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((109/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(91/50 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(4144723/1000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((17791/50000 : ℚ) : ℝ))) (hy : (((91/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((109/50 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((17791/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(131098391/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((43491/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72291/50000 : ℚ) : ℝ))) (hy : (((43491/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72291/50000 : ℚ) : ℝ))) (hz : (((43491/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72291/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (493830169/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((107627/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((145027/150000 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((179/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (115760007/1000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((179/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((221/200 : ℚ) : ℝ))) (hy : (((179/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/200 : ℚ) : ℝ))) (hz : (((107627/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((145027/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1432252661/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58123/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((58123/150000 : ℚ) : ℝ))) (hz : (((179/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((221/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(179/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(27183313/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((58123/150000 : ℚ) : ℝ))) (hy : (((179/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((221/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((58123/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(307865889/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((123473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((223873/150000 : ℚ) : ℝ))) (hy : (((123473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((223873/150000 : ℚ) : ℝ))) (hz : (((123473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((223873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (422581263/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((105127/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((147527/150000 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((22/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((28/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (544561119/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((22/25 : ℚ) : ℝ) ≤ x ∧ x ≤ ((28/25 : ℚ) : ℝ))) (hy : (((22/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((28/25 : ℚ) : ℝ))) (hz : (((105127/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((147527/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1368891989/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62873/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((62873/150000 : ℚ) : ℝ))) (hz : (((44/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((56/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(44/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(35103991/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((62873/150000 : ℚ) : ℝ))) (hy : (((44/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((56/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((62873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(179410957/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((116473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((230873/150000 : ℚ) : ℝ))) (hy : (((116473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((230873/150000 : ℚ) : ℝ))) (hz : (((116473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((230873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (358998283/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((34209/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((50009/50000 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((173/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (5114291/50000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((173/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((227/200 : ℚ) : ℝ))) (hy : (((173/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/200 : ℚ) : ℝ))) (hz : (((34209/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((50009/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1309174427/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22541/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((22541/50000 : ℚ) : ℝ))) (hz : (((173/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((227/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(173/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(715413/80000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((22541/50000 : ℚ) : ℝ))) (hy : (((173/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((227/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((22541/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(415513671/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((36491/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((79291/50000 : ℚ) : ℝ))) (hy : (((36491/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((79291/50000 : ℚ) : ℝ))) (hz : (((36491/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((79291/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (37874047/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((100127/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((152527/150000 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((17/20 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/20 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (479495441/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((17/20 : ℚ) : ℝ) ≤ x ∧ x ≤ ((23/20 : ℚ) : ℝ))) (hy : (((17/20 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/20 : ℚ) : ℝ))) (hz : (((100127/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((152527/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (156601227/1250000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72373/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((72373/150000 : ℚ) : ℝ))) (hz : (((17/10 : ℚ) : ℝ) ≤ z ∧ z ≤ ((23/10 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(17/10 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(112503901/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((72373/150000 : ℚ) : ℝ))) (hy : (((17/10 : ℚ) : ℝ) ≤ y ∧ y ≤ ((23/10 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((72373/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(239192161/5000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((102473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((244873/150000 : ℚ) : ℝ))) (hy : (((102473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((244873/150000 : ℚ) : ℝ))) (hz : (((102473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((244873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (127081219/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((97627/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((155027/150000 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((167/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/200 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (179530931/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((167/200 : ℚ) : ℝ) ≤ x ∧ x ≤ ((233/200 : ℚ) : ℝ))) (hy : (((167/200 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/200 : ℚ) : ℝ))) (hz : (((97627/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((155027/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (1199601493/10000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((77123/150000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((77123/150000 : ℚ) : ℝ))) (hz : (((167/100 : ℚ) : ℝ) ≤ z ∧ z ≤ ((233/100 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(167/100 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(8745739/625000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((77123/150000 : ℚ) : ℝ))) (hy : (((167/100 : ℚ) : ℝ) ≤ y ∧ y ≤ ((233/100 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((77123/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(109570571/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((95473/150000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((251873/150000 : ℚ) : ℝ))) (hy : (((95473/150000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((251873/150000 : ℚ) : ℝ))) (hz : (((95473/150000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((251873/150000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (50706907/2500000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((31709/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((52509/50000 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((41/50 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/50 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (419470327/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((41/50 : ℚ) : ℝ) ≤ x ∧ x ≤ ((59/50 : ℚ) : ℝ))) (hy : (((41/50 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/50 : ℚ) : ℝ))) (hz : (((31709/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((52509/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (574666831/5000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27291/50000 : ℚ) : ℝ))) (hy : (((0 : ℚ) : ℝ) ≤ y ∧ y ≤ ((27291/50000 : ℚ) : ℝ))) (hz : (((41/25 : ℚ) : ℝ) ≤ z ∧ z ≤ ((59/25 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(41/25 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(172190521/10000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((0 : ℚ) : ℝ) ≤ x ∧ x ≤ ((27291/50000 : ℚ) : ℝ))) (hy : (((41/25 : ℚ) : ℝ) ≤ y ∧ y ≤ ((59/25 : ℚ) : ℝ))) (hz : (((0 : ℚ) : ℝ) ≤ z ∧ z ≤ ((27291/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+(0 : ℝ)^p), (((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))≤(124857923/2000000000 : ℝ)) ∧
  (∀ (p x y z : ℝ) (hp : (((781/250 : ℚ) : ℝ) ≤ p ∧ p ≤ ((391/125 : ℚ) : ℝ)))
    (hx : (((29491/50000 : ℚ) : ℝ) ≤ x ∧ x ≤ ((86291/50000 : ℚ) : ℝ))) (hy : (((29491/50000 : ℚ) : ℝ) ≤ y ∧ y ≤ ((86291/50000 : ℚ) : ℝ))) (hz : (((29491/50000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((86291/50000 : ℚ) : ℝ)))
    (mass : 0<x^p+y^p+z^p), (30827157/2000000000 : ℝ)≤(((x*y)^(p-2))/(x^p+y^p+z^p)^(2-1/p))) := by
  exact ⟨HlawkaSchatten.MiddlePrimal.minor310Cell6Weight0,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight1,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight2,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight3,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight4,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight5,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight6,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight7,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight8,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight9,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight10,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight11,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight12,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight13,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight14,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight15,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight16,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight17,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight18,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight19,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight20,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight21,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight22,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight23,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight24,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight25,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight26,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight27,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight28,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight29,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight30,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight31,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight32,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight33,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight34,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight35,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight36,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight37,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight38,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight39,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight40,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight41,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight42,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight43,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight44,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight45,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight46,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight47,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight48,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight49,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight50,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight51,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight52,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight53,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight54,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight55,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight56,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight57,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight58,
    HlawkaSchatten.MiddlePrimal.minor310Cell6Weight59⟩

#print axioms solution
