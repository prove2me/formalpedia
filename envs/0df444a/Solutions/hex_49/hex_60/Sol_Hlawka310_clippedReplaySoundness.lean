-- Prove2me | solution 1 for Hlawka310.clippedReplaySoundness
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:42:32.807413+00:00
-- url     : https://prove2.me/submissions/a76a20b8-4701-42c6-9702-3ae89066ed79

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

open scoped BigOperators

namespace HlawkaSchatten.LinearCertificate





private theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate

end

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

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false


private theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

private theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

private theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

private theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold

end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

private theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq



private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

private theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]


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

private theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

private theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩


private theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]


private theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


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


private theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩





private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

private theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_curvature_absolute {p x : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hx : x∈Icc (1:ℝ) 2) :
    |p*(p-1)*x^(p-2)|≤12 := by
  have hE : x^(p-2)≤2 := by
    have H := Real.rpow_le_rpow_of_exponent_le hx.1 (show p-2≤1 by linarith only [hp₁])
    rw [Real.rpow_one] at H
    exact H.trans hx.2
  have hXp : 0≤x^(p-2) := Real.rpow_nonneg (zero_le_one.trans hx.1) _
  have hP : |p-1|≤2 := abs_le.mpr ⟨by linarith only [hp],by linarith only [hp₁]⟩
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hXp]
  calc
    _ ≤ (3*2)*(2:ℝ) := mul_le_mul (mul_le_mul hp₁ hP (abs_nonneg _) (by norm_num)) hE hXp (by norm_num)
    _ = _ := by norm_num

private theorem rpow_parabola_convex {p σ : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hs : |σ|≤1) :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x => 6*x^2+σ*x^p) := by
  let f := fun x : ℝ => 6*x^2+σ*x^p
  let d := fun x : ℝ => 12*x+σ*(p*x^(p-1))
  let dd := fun x : ℝ => 12+σ*(p*(p-1)*x^(p-2))
  have hf (x : ℝ) (hx : 0<x) : HasDerivAt f (d x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul (6:ℝ)).add
      ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [d]; simp [id_eq]; ring
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt d (dd x) x := by
    have H := ((hasDerivAt_id x).const_mul (12:ℝ)).add
      (((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hx.ne')).const_mul p).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [dd]; rw [show p-1-1=p-2 by ring]; ring
  have hCont : Continuous f := by
    unfold f
    exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul (Real.continuous_rpow_const hp))
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hCont.continuousOn
      (fun x hx => (hf x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx => (hd x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
  intro x hx
  have H := rpow_curvature_absolute hp hp₁ (interior_subset hx)
  have H' : |σ*(p*(p-1)*x^(p-2))|≤12 := by
    rw [abs_mul]
    exact (mul_le_mul hs H (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  change 0≤dd x
  dsimp [dd]
  linarith only [(abs_le.mp H').1]

private theorem rpow_secant_mantissa {p a b θ : ℝ} (hp : 0≤p) (hp₁ : p≤3)
    (ha : a∈Icc (1:ℝ) 2) (hb : b∈Icc (1:ℝ) 2) (ht : 0≤θ) (ht' : θ≤1) :
    let s := θ*a^p+(1-θ)*b^p
    let e := 6*θ*(1-θ)*(b-a)^2
    s-e≤(θ*a+(1-θ)*b)^p ∧ (θ*a+(1-θ)*b)^p≤s+e := by
  have ht₂ : 0≤1-θ := sub_nonneg.mpr ht'
  have hsum : θ+(1-θ)=1 := by ring
  have h1 : |(1:ℝ)|≤1 := by norm_num
  have hN : |(-1:ℝ)|≤1 := by norm_num
  have HU := (rpow_parabola_convex hp hp₁ h1).2 ha hb ht ht₂ hsum
  have HL := (rpow_parabola_convex hp hp₁ hN).2 ha hb ht ht₂ hsum
  simp only [smul_eq_mul,one_mul,neg_one_mul] at HU HL
  have he : θ*(6*a^2)+(1-θ)*(6*b^2)-6*(θ*a+(1-θ)*b)^2=6*θ*(1-θ)*(b-a)^2 := by ring
  dsimp only
  exact ⟨by linarith only [HL,he],by linarith only [HU,he]⟩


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


private theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩


private theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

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

private theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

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

open MeasureTheory Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem laplaceKernel_bounds {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    0≤1-Real.exp (-(s*t)) ∧ 1-Real.exp (-(s*t))≤s*t ∧ 1-Real.exp (-(s*t))≤1 := by
  have hn := mul_nonneg hs ht
  have he := Real.add_one_le_exp (-(s*t))
  have hp := Real.exp_pos (-(s*t))
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn)),
    by linarith only [he],by linarith only [hp]⟩

private theorem laplacePowerKernel_nonneg {β s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    0≤laplacePowerKernel β s t :=
  mul_nonneg (laplaceKernel_bounds hs ht).1 (Real.rpow_nonneg ht _)

private theorem laplacePowerKernel_le_exp {β s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    laplacePowerKernel β s t≤2*Real.exp s*laplacePowerKernel β 1 t := by
  have hExp := Real.add_one_le_exp t
  have ht1 : 0<1+t := by linarith only [ht]
  have hInverse : Real.exp (-t)≤(1+t)⁻¹ := by
    rw [Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) ht1]
    linarith only [hExp]
  have hFraction : t/(1+t) ≤ 1-Real.exp (-t) := by
    have E : t/(1+t)=1-(1+t)⁻¹ := by field_simp <;> ring
    rw [E]
    linarith only [hInverse]
  have hmin : min t 1≤2*(t/(1+t)) := by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h,← mul_div_assoc,le_div_iff₀ ht1]
      have H := mul_le_mul_of_nonneg_right h ht
      nlinarith only [H]
    · rw [min_eq_right h,← mul_div_assoc,le_div_iff₀ ht1]
      linarith only [h]
  have H := laplaceKernel_bounds hs ht
  have hfirst : 1-Real.exp (-(s*t))≤Real.exp s*min t 1 := by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h]
      have he := Real.add_one_le_exp s
      exact H.2.1.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) ht)
    · rw [min_eq_right h,mul_one]
      exact H.2.2.trans (Real.one_le_exp_iff.mpr hs)
  have hl := hfirst.trans (mul_le_mul_of_nonneg_left
    (hmin.trans (mul_le_mul_of_nonneg_left hFraction (by positivity))) (Real.exp_pos s).le)
  unfold laplacePowerKernel
  rw [one_mul]
  have hd := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg ht (-β-1))
  simpa only [mul_left_comm,mul_assoc] using hd

private theorem laplacePowerKernel_integrable {β s : ℝ} (hβ : 0<β) (hβ₁ : β<1) (hs : 0≤s) :
    IntegrableOn (laplacePowerKernel β s) (Ioi 0) := by
  have hmeas : Measurable (laplacePowerKernel β s) := by unfold laplacePowerKernel; fun_prop
  have hsmall : IntegrableOn (fun t : ℝ => t^(-β)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith only [hβ₁])
  have hlarge : IntegrableOn (fun t : ℝ => t^(-β-1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith only [hβ]) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 from zero_le_one)]
  apply IntegrableOn.union
  · apply (hsmall.const_mul s).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H := laplaceKernel_bounds hs ht.1.le
    have htp := Real.rpow_nonneg ht.1.le (-β-1)
    rw [Real.norm_eq_abs,laplacePowerKernel,abs_of_nonneg (mul_nonneg H.1 htp)]
    calc
      _ ≤ (s*t)*t^(-β-1) := mul_le_mul_of_nonneg_right H.2.1 htp
      _ = s*t^(-β) := by rw [mul_assoc,mul_comm t,← Real.rpow_add_one ht.1.ne',sub_add_cancel]
  · apply hlarge.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := zero_lt_one.trans ht
    have H := laplaceKernel_bounds hs ht'.le
    have htp := Real.rpow_nonneg ht'.le (-β-1)
    rw [Real.norm_eq_abs,laplacePowerKernel,abs_of_nonneg (mul_nonneg H.1 htp)]
    exact (mul_le_mul_of_nonneg_right H.2.2 htp).trans_eq (one_mul _)

private theorem laplacePowerMass_pos {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    0<laplacePowerMass β := by
  unfold laplacePowerMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (laplacePowerKernel_integrable hβ hβ₁ zero_le_one)]
  · have hsupport : Function.support (laplacePowerKernel β 1) ∩ Ioi 0=Ioi 0 := by
      apply inter_eq_right.mpr
      intro t ht
      have ht' : 0<t := ht
      have H : 0<1-Real.exp (-(1*t)) := by
        apply sub_pos.mpr
        rw [Real.exp_lt_one_iff,one_mul]
        exact neg_neg_of_pos ht'
      exact (mul_pos H (Real.rpow_pos_of_pos ht' _)).ne'
    rw [hsupport,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (laplaceKernel_bounds zero_le_one ht.le).1 (Real.rpow_nonneg ht.le _)

private theorem integral_laplacePowerKernel {β s : ℝ} (hβ : 0<β) (hs : 0≤s) :
    (∫ t in Ioi (0:ℝ), laplacePowerKernel β s t)=s^β*laplacePowerMass β := by
  rcases hs.eq_or_lt with hzero | hpos
  · simp [← hzero,laplacePowerKernel,Real.zero_rpow hβ.ne']
  have hterm (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      laplacePowerKernel β s t=s^(β+1)*laplacePowerKernel β 1 (s*t) := by
    have ht' : 0<t := ht
    have hpow : s^(β+1)*s^(-β-1)=1 := by
      rw [← Real.rpow_add hpos,show β+1+(-β-1)=0 by ring,Real.rpow_zero]
    simp only [laplacePowerKernel,one_mul,Real.mul_rpow hpos.le ht'.le]
    linear_combination -(1-Real.exp (-(s*t)))*t^(-β-1)*hpow
  calc
    _ = ∫ t in Ioi (0:ℝ), s^(β+1)*laplacePowerKernel β 1 (s*t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hterm t ht
    _ = s^(β+1)*(s⁻¹*laplacePowerMass β) := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hpos]
      simp [laplacePowerMass]
    _ = _ := by rw [Real.rpow_add_one hpos.ne',mul_assoc,← mul_assoc s,
        mul_inv_cancel₀ hpos.ne',one_mul]


end HlawkaSchatten.Threshold

end

section

open MeasureTheory Set Filter
open scoped NNReal Topology BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false




private theorem gridAbscissa_pos (n : ℕ) (i : LaplaceGrid n) : 0<gridAbscissa n i := by
  unfold gridAbscissa
  positivity

private theorem gridCell_subset_pos (n : ℕ) (i : LaplaceGrid n) : gridCell n i⊆Ioi 0 := by
  intro t ht
  exact (gridAbscissa_pos n i).trans_le ht.1

private theorem gridCell_unique {n : ℕ} {i j : LaplaceGrid n} {t : ℝ}
    (hi : t∈gridCell n i) (hj : t∈gridCell n j) : i=j := by
  have hsep {a b : LaplaceGrid n} (hab : a<b) (ha : t∈gridCell n a) (hb : t∈gridCell n b) : False := by
    have hi : a.val<b.val := hab
    have h : a.val+1≤b.val := by omega
    have h' : (a.val:ℝ)+1≤(b.val:ℝ) := by exact_mod_cast h
    have hcross : ((a.val:ℝ)+2)/((n:ℝ)+1)≤gridAbscissa n b := by
      exact div_le_div_of_nonneg_right (by linarith only [h']) (by positivity)
    exact (ha.2.trans_le (hcross.trans hb.1)).false
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hsep h hi hj).elim
  · rfl
  · exact (hsep h hj hi).elim

private theorem gridCell_eventually {t : ℝ} (ht : 0<t) :
    ∀ᶠ n : ℕ in atTop, ∃ i : LaplaceGrid n, t∈gridCell n i := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (eventually_gt_atTop (max t (1/t)))] with n hn
  let N : ℝ := (n:ℝ)+1
  have hN0 : 0<N := by dsimp [N]; positivity
  have htN : t<N := (le_max_left _ _).trans_lt hn
  have hTN : 1≤N*t := by
    have h := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hn)
    exact h.le
  let k := ⌊N*t⌋₊
  have hk₁ : 1≤k := by exact Nat.le_floor (by exact_mod_cast hTN)
  have hkLo : (k:ℝ)≤N*t := Nat.floor_le (mul_nonneg hN0.le ht.le)
  have hkHi : N*t<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk₂ : k<(n+1)^2 := by
    have h : (k:ℝ)<((n:ℝ)+1)^2 := by
      have H := mul_lt_mul_of_pos_left htN hN0
      nlinarith only [hkLo,H,show N=(n:ℝ)+1 from rfl]
    exact_mod_cast h
  let i : LaplaceGrid n := ⟨k-1,by omega⟩
  have hi : i.val+1=k := by dsimp [i]; omega
  have hi' : (i.val:ℝ)+1=k := by exact_mod_cast hi
  refine ⟨i,?_⟩
  change ((i.val:ℝ)+1)/N≤t ∧ t<((i.val:ℝ)+2)/N
  rw [div_le_iff₀ hN0,lt_div_iff₀ hN0]
  rw [mul_comm t]
  constructor
  · linarith only [hi',hkLo]
  · linarith only [hi',hkHi]


private theorem gridIntegrand_on_cell {α s t : ℝ} {n : ℕ} {i : LaplaceGrid n}
    (ht : t∈gridCell n i) :
    gridIntegrand α s n t=(1-Real.exp (-(s*gridAbscissa n i)))*t^(-α-1) := by
  unfold gridIntegrand
  rw [Finset.sum_eq_single i,Set.indicator_of_mem ht]
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj => hji (gridCell_unique hj ht)) _
  · simp

private theorem gridIntegrand_nonneg_le {α s t : ℝ} (hs : 0≤s) (ht : 0<t) (n : ℕ) :
    0≤gridIntegrand α s n t ∧ gridIntegrand α s n t≤laplacePowerKernel α s t := by
  by_cases h : ∃ i : LaplaceGrid n, t∈gridCell n i
  · obtain ⟨i,hi⟩ := h
    rw [gridIntegrand_on_cell hi]
    have ha := gridAbscissa_pos n i
    refine ⟨mul_nonneg (laplaceKernel_bounds hs ha.le).1 (Real.rpow_nonneg ht.le _),?_⟩
    have H := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hi.1 hs))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left H 1) (Real.rpow_nonneg ht.le _)
  · push Not at h
    simp only [gridIntegrand,Set.indicator_of_notMem (h _),Finset.sum_const_zero]
    exact ⟨le_rfl,laplacePowerKernel_nonneg hs ht.le⟩

private theorem gridIntegrand_tendsto {α s t : ℝ} (hs : 0≤s) (ht : 0<t) :
    Tendsto (fun n => gridIntegrand α s n t) atTop (𝓝 (laplacePowerKernel α s t)) := by
  let inner (n : ℕ) : ℝ := (1-Real.exp (-(s*(t-1/((n:ℝ)+1)))))*t^(-α-1)
  have hlower : Tendsto inner atTop (𝓝 (laplacePowerKernel α s t)) := by
    have H : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hT : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have J := Real.continuous_exp.continuousAt.tendsto.comp (((hT.sub H).const_mul s).neg)
    simpa [inner,laplacePowerKernel,Function.comp_def] using (hOne.sub J).mul_const (t^(-α-1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds _
    (Filter.Eventually.of_forall fun n => (gridIntegrand_nonneg_le hs ht n).2)
  filter_upwards [gridCell_eventually ht] with n hn
  obtain ⟨i,hi⟩ := hn
  rw [gridIntegrand_on_cell hi]
  have hr : t<gridAbscissa n i+1/((n:ℝ)+1) := by
    unfold gridAbscissa
    rw [← add_div,show (i.val:ℝ)+1+1=(i.val:ℝ)+2 by ring]
    exact hi.2
  have H := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (show t-1/((n:ℝ)+1)≤gridAbscissa n i by linarith only [hr]) hs))
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left H 1) (Real.rpow_nonneg ht.le _)

private theorem gridMoment_integrable {α : ℝ} (hα : 0<α) (n : ℕ) (i : LaplaceGrid n) :
    IntegrableOn (fun t : ℝ => t^(-α-1)) (gridCell n i) := by
  have hab := gridAbscissa_pos n i
  refine (integrableOn_Ioi_rpow_of_lt (by linarith only [hα]) (half_pos hab)).mono_set ?_
  intro t ht
  exact (half_lt_self hab).trans_le ht.1



private theorem gridBernstein_nonneg {α s : ℝ} (hs : 0≤s) (n : ℕ) : 0≤gridBernstein α s n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (laplaceKernel_bounds hs (gridAbscissa_pos n i).le).1

private theorem integral_gridIntegrand {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (n : ℕ) :
    (∫ t in Ioi (0:ℝ),gridIntegrand α s n t)=gridBernstein α s n*laplacePowerMass α := by
  have hm := laplacePowerMass_pos hα hα₁
  unfold gridIntegrand gridBernstein
  rw [integral_finsetSum,Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i _
    have hsCell : MeasurableSet (gridCell n i) := measurableSet_Ico
    have sub := gridCell_subset_pos n i
    rw [integral_indicator hsCell,Measure.restrict_restrict hsCell,inter_eq_left.mpr sub,
      integral_const_mul]
    have hI : 0≤∫ t in gridCell n i,t^(-α-1) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hsCell] with t ht
      exact Real.rpow_nonneg (sub ht).le _
    rw [gridRate,Real.coe_toNNReal _ (div_nonneg hI hm.le)]
    field_simp [hm.ne']
  · intro i _
    exact ((integrable_indicator_iff measurableSet_Ico).mpr
      ((gridMoment_integrable hα n i).const_mul _)).restrict

private theorem gridBernstein_le_rpow {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (hs : 0≤s) (n : ℕ) :
    gridBernstein α s n≤s^α := by
  refine le_of_mul_le_mul_right ?_ (laplacePowerMass_pos hα hα₁)
  rw [← integral_gridIntegrand hα hα₁,← integral_laplacePowerKernel hα hs]
  have hterm (i : LaplaceGrid n) :
      Integrable ((gridCell n i).indicator (fun t : ℝ =>
        (1-Real.exp (-(s*gridAbscissa n i)))*t^(-α-1))) :=
    (integrable_indicator_iff measurableSet_Ico).mpr ((gridMoment_integrable hα n i).const_mul _)
  have hi : IntegrableOn (gridIntegrand α s n) (Ioi 0) := by
    have H := integrable_finsetSum Finset.univ (fun i _ => hterm i)
    exact H.restrict
  apply integral_mono_ae hi (laplacePowerKernel_integrable hα hα₁ hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (gridIntegrand_nonneg_le hs ht n).2

private theorem gridBernstein_tendsto {α s : ℝ} (hα : 0<α) (hα₁ : α<1) (hs : 0≤s) :
    Tendsto (gridBernstein α s) atTop (𝓝 (s^α)) := by
  have meas (n : ℕ) : Measurable (gridIntegrand α s n) := by
    unfold gridIntegrand
    apply Finset.measurable_sum
    intro i _
    exact Measurable.indicator (by fun_prop) measurableSet_Ico
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun n => gridIntegrand α s n) (f:=laplacePowerKernel α s)
    (laplacePowerKernel α s) (fun n => (meas n).aestronglyMeasurable)
    (laplacePowerKernel_integrable hα hα₁ hs) (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have H := gridIntegrand_nonneg_le (α:=α) hs ht n
      simpa only [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact gridIntegrand_tendsto hs ht)
  simp_rw [integral_gridIntegrand hα hα₁,integral_laplacePowerKernel hα hs] at H
  have HT := H.div_const (laplacePowerMass α)
  simpa only [mul_div_cancel_right₀ _ (laplacePowerMass_pos hα hα₁).ne'] using HT


end HlawkaSchatten.Threshold

end

section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem poisson_laplace_terms (r : ℝ≥0) (t : ℝ) (n : ℕ) :
    Real.exp (- (r:ℝ)) * (r:ℝ)^n / n.factorial * Real.exp (-(t*(n:ℝ))) =
      Real.exp (- (r:ℝ))*(((r:ℝ)*Real.exp (-t))^n/n.factorial) := by
  rw [mul_pow,← Real.exp_nat_mul]
  rw [show (n:ℝ)*(-t)= -(t*(n:ℝ)) by ring]
  ring

private theorem integrable_poisson_laplace (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => Real.exp (-(t*(n:ℝ)))) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simp_rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),poisson_laplace_terms]
  exact (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp (-t))).summable.mul_left _

private theorem integral_poisson_laplace (r : ℝ≥0) (t : ℝ) :
    (∫ n : ℕ, Real.exp (-(t*(n:ℝ))) ∂poissonMeasure r)=
      Real.exp ((r:ℝ)*(Real.exp (-t)-1)) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul,poisson_laplace_terms]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp (-t))).tsum_eq,
    ← Real.exp_eq_exp_ℝ,← Real.exp_add]
  congr 1
  ring



private theorem poisson_family_product {ι : Type*} [Fintype ι] (a : ι → ℝ) (n : ι → ℕ) :
    Real.exp (-(∑ i,a i*(n i:ℝ)))=∏ i,Real.exp (-(a i*(n i:ℝ))) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]

private theorem integrable_poisson_family_laplace {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (fun n : ι → ℕ => Real.exp (-(∑ i,a i*(n i:ℝ)))) (poissonFamily r) := by
  simp_rw [poissonFamily,poisson_family_product]
  exact Integrable.fintype_prod fun i => integrable_poisson_laplace (r i) (a i)

private theorem integral_poisson_family_laplace {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    (∫ n : ι → ℕ, Real.exp (-(∑ i,a i*(n i:ℝ))) ∂poissonFamily r)=
      Real.exp (∑ i,(r i:ℝ)*(Real.exp (-(a i))-1)) := by
  calc
    _ = ∫ n : ι → ℕ, (∏ i,Real.exp (-(a i*(n i:ℝ)))) ∂poissonFamily r := by
      simp_rw [poisson_family_product]
    _ = ∏ i, ∫ n : ℕ, Real.exp (-(a i*(n:ℝ))) ∂poissonMeasure (r i) := by
      exact integral_fintype_prod_eq_prod (fun i (n : ℕ) => Real.exp (-(a i*(n:ℝ))))
    _ = _ := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => integral_poisson_laplace (r i) (a i)


end HlawkaSchatten.Threshold

end

section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem poissonSum_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i,0≤a i)
    (n : ι → ℕ) : 0≤poissonSum a n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Nat.cast_nonneg _)

private theorem poissonSum_scale {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : ℝ) (n : ι → ℕ) :
    poissonSum (fun i => s*a i) n=s*poissonSum a n := by
  simp only [poissonSum,mul_assoc,Finset.mul_sum]

private theorem integrable_exp_poisson_sum {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (fun n => Real.exp (poissonSum a n)) (poissonFamily r) := by
  have h := integrable_poisson_family_laplace r (fun i => -a i)
  simp only [neg_mul,Finset.sum_neg_distrib,neg_neg] at h
  exact h

private theorem integrable_poisson_sum_rpow {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) {a : ι → ℝ}
    {β : ℝ} (hβ : 0≤β) (hβ₁ : β≤1) (ha : ∀ i,0≤a i) :
    Integrable (fun n => (poissonSum a n)^β) (poissonFamily r) := by
  have hm : Measurable (fun n => (poissonSum a n)^β) := by unfold poissonSum; fun_prop
  apply (integrable_exp_poisson_sum r a).mono' hm.aestronglyMeasurable
  filter_upwards [] with n
  have h := poissonSum_nonneg ha n
  have hpow : (poissonSum a n)^β≤1+poissonSum a n := by
    rcases le_total (poissonSum a n) 1 with H | H
    · exact ((Real.rpow_le_rpow h H hβ).trans_eq (Real.one_rpow _)).trans (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le H hβ₁).trans_eq (Real.rpow_one _)).trans (by linarith)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h _)]
  exact hpow.trans (by linarith only [Real.add_one_le_exp (poissonSum a n)])

private theorem poisson_laplace_kernel_integrable {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    {a : ι → ℝ} (ha : ∀ i,0≤a i) {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    Integrable (fun v : (ι → ℕ) × ℝ => laplacePowerKernel β (poissonSum a v.1) v.2)
      ((poissonFamily r).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm : Measurable (fun v : (ι → ℕ) × ℝ => laplacePowerKernel β (poissonSum a v.1) v.2) := by
    unfold laplacePowerKernel poissonSum
    fun_prop
  have hprod := ((integrable_exp_poisson_sum r a).const_mul 2).mul_prod
    (laplacePowerKernel_integrable hβ hβ₁ zero_le_one)
  apply hprod.mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ v : (ι → ℕ) × ℝ ∂((poissonFamily r).prod (volume.restrict (Ioi (0:ℝ)))), 0<v.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
  filter_upwards [ht] with v hv
  have hpos := poissonSum_nonneg ha v.1
  rw [Real.norm_eq_abs,abs_of_nonneg (laplacePowerKernel_nonneg hpos hv.le)]
  exact laplacePowerKernel_le_exp hpos hv.le

private theorem poisson_sum_rpow_representation {ι : Type*} [Fintype ι] (r : ι → ℝ≥0)
    {a : ι → ℝ} (ha : ∀ i,0≤a i) {β : ℝ} (hβ : 0<β) (hβ₁ : β<1) :
    (∫ n, (poissonSum a n)^β ∂poissonFamily r)*laplacePowerMass β =
      ∫ t in Ioi (0:ℝ), (1-Real.exp (-∑ i,(r i:ℝ)*(1-Real.exp (-(t*a i)))))*t^(-β-1) := by
  calc
    _ = ∫ n, (∫ t in Ioi (0:ℝ),laplacePowerKernel β (poissonSum a n) t) ∂poissonFamily r := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun n =>
        (integral_laplacePowerKernel hβ (poissonSum_nonneg ha n)).symm)
    _ = ∫ t in Ioi (0:ℝ), (∫ n,laplacePowerKernel β (poissonSum a n) t ∂poissonFamily r) :=
      integral_integral_swap (poisson_laplace_kernel_integrable r ha hβ hβ₁)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      have hLaplace := integrable_poisson_family_laplace r (fun i => t*a i)
      change Integrable (fun n => Real.exp (-(poissonSum (fun i => t*a i) n))) (poissonFamily r) at hLaplace
      simp only [poissonSum_scale] at hLaplace
      have hg := integral_poisson_family_laplace r (fun i => t*a i)
      change (∫ n,Real.exp (-(poissonSum (fun i => t*a i) n)) ∂poissonFamily r)=_ at hg
      simp only [poissonSum_scale] at hg
      have hSwap (n : ι → ℕ) : poissonSum a n*t=t*poissonSum a n := mul_comm _ _
      simp only [laplacePowerKernel,hSwap,integral_mul_const]
      rw [integral_sub (integrable_const _) hLaplace,hg,integral_const,probReal_univ,one_smul]
      have hsign : (∑ i,(r i:ℝ)*(Real.exp (-(t*a i))-1))=
          -(∑ i,(r i:ℝ)*(1-Real.exp (-(t*a i)))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsign]


end HlawkaSchatten.Threshold

end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
private theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
private theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
private theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
private theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
private theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
private theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
private theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
private theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
private theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
private theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
private theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
private theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
private theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
private theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
private theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
private theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
private theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
private theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
private theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
private theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
private theorem rpow_le_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (m k : ℕ) (hk : 0 < k)
    (h : x ^ m ≤ X ^ k) : x ^ ((m : ℝ) / k) ≤ X := by
  have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
  rw [e]
  calc (x ^ m) ^ ((k : ℝ)⁻¹) ≤ (X ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X := Real.pow_rpow_inv_natCast hX hk.ne'
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

private theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm

private theorem power12over11_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^12 ≤ y^11) : x^(12/11 : ℝ) ≤ y := by
  have hr := Real.rpow_le_rpow (pow_nonneg hx 12) h (by norm_num : (0 : ℝ) ≤ 1/11)
  rw [← Real.rpow_natCast x 12, ← Real.rpow_natCast y 11,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy] at hr
  norm_num at hr ⊢
  exact hr

private theorem norm_support12 (w v x : Fin 3 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, |w i|^12 ≤ (v i)^11)
    (hs : (∑ i, v i) ≤ 1) : (∑ i, w i*x i) ≤ lpNorm 12 x := by
  apply norm_support (q := 12/11)
    (Real.holderConjugate_iff.mpr (by norm_num))
  exact (Finset.sum_le_sum fun i _ => power12over11_upper (abs_nonneg _) (hv i) (hp i)).trans hs

private theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

private theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

private theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel


private theorem oriented_frame {p q k d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : RelativeOrientedData p q k d X) : Frame p k (3*q) d X := by
  constructor
  · simpa [Fin.sum_univ_three] using h.sum
  · simpa [total_eq] using h.norm_le_total
  · simpa [total_eq] using h.total_one
  · simpa [total_eq] using h.total_cap.le
  · intro i;fin_cases i
    · simpa [pair0] using h.main0
    · simpa [pair1] using h.main1
    · simpa [pair2] using h.main2
  · intro i h';fin_cases i
    · simpa [pair0] using h.max0 h'
    · simpa [pair1] using h.max1 h'
    · simpa [pair2] using h.max2 h'
  · simpa [total_eq,Fin.sum_univ_three,pair0,pair1,pair2] using h.linear_failure

private theorem total_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) :
    total (relabel e X) = total X ∘ e := by
  ext h
  simp only [total,Finset.sum_apply,relabel,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => X j (e h))

private theorem pair_relabel (e : Equiv.Perm (Fin 3)) (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (relabel e X) i = pair X (e i) ∘ e := by
  ext h
  simp [pair,total_relabel,relabel]

private theorem frame_relabel {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (h : Frame p k A d X) (e : Equiv.Perm (Fin 3)) : Frame p k A d (relabel e X) := by
  have hr (j : Fin 3) : lpNorm p (relabel e X j) = lpNorm p (X (e j)) :=
    lpNorm_comp_equiv p (X (e j)) e
  have ht : lpNorm p (total (relabel e X)) = lpNorm p (total X) := by
    rw [total_relabel,lpNorm_comp_equiv]
  have hp (i : Fin 3) : lpNorm p (pair (relabel e X) i) = lpNorm p (pair X (e i)) := by
    rw [pair_relabel,lpNorm_comp_equiv]
  constructor
  · simp_rw [hr];rw [Equiv.sum_comp e (fun j => lpNorm p (X j))];exact h.sum
  · intro j;rw [hr,ht];exact h.row_total (e j)
  · rw [ht];exact h.total_one
  · rw [ht];exact h.total_cap
  · intro i;rw [hp,pair_relabel];exact h.main (e i)
  · intro i j;rw [pair_relabel];exact h.maximal (e i) (e j)
  · simp_rw [ht,hp];rw [Equiv.sum_comp e (fun i => lpNorm p (pair X i))];exact h.linear_failure

private theorem frame_box_of_base {p k A d ell u v w rho : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      -u ≤ X 0 0 ∧ X 0 0 ≤ -ell ∧ v ≤ X 0 1 ∧ X 0 1 ≤ w)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      -u ≤ X (e 0) (e 0) ∧ X (e 0) (e 0) ≤ -ell ∧
      v ≤ X (e 0) (e 1) ∧ X (e 0) (e 1) ≤ w := by
    apply base (relabel e X) (frame_relabel hX e)
    · intro i j hij
      rw [pair_relabel]
      exact hsign (e i) (e j) (e.injective.ne hij)
    · intro i j hij
      rw [pair_relabel]
      exact hratio (e i) (e j) (e.injective.ne hij)
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro j i
  fin_cases j <;> fin_cases i <;> simp only [ite_true,ite_false]
  · exact ⟨h0.1,h0.2.1⟩
  · exact h0.2.2
  · exact h12.2.2
  · exact h01.2.2
  · exact ⟨h01.1,h01.2.1⟩
  · exact h120.2.2
  · exact h201.2.2
  · exact h02.2.2
  · exact ⟨h02.1,h02.2.1⟩

private theorem frame_ratio_of_base {p k A d rho R : ℝ}
    (base : ∀ X : Fin 3 → Fin 3 → ℝ, Frame p k A d X →
      (∀ i h, i ≠ h → 0 ≤ pair X i h) →
      (∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) →
      pair X 0 1 ≤ R*pair X 0 0)
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p k A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ R*pair X i i := by
  have permuted (e : Equiv.Perm (Fin 3)) :
      pair X (e 0) (e 1) ≤ R*pair X (e 0) (e 0) := by
    have hh := base (relabel e X) (frame_relabel hX e)
      (fun i j hij => by rw [pair_relabel];exact hsign (e i) (e j) (e.injective.ne hij))
      (fun i j hij => by rw [pair_relabel];exact hratio (e i) (e j) (e.injective.ne hij))
    simpa only [pair_relabel,Function.comp_apply] using hh
  have h0 := permuted (Equiv.refl (Fin 3))
  have h01 := permuted (Equiv.swap (0 : Fin 3) 1)
  have h02 := permuted (Equiv.swap (0 : Fin 3) 2)
  have h12 := permuted (Equiv.swap (1 : Fin 3) 2)
  have h120 := permuted ((Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1))
  have h201 := permuted ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2))
  norm_num [Equiv.swap_apply_def] at h0 h01 h02 h12 h120 h201
  intro i j hij
  rw [abs_of_nonneg (hsign i j hij)]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first | exact h0 | exact h01 | exact h02 | exact h12 | exact h120 | exact h201

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)

private theorem frame_linear_data {p k A d : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : Frame p k A d X) :
    LinearData k A d X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · exact h.main
  · exact h.maximal
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

private theorem linear_data_bounds {k A d T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : LinearData k A d X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]

private theorem positive_pair_majorant {p a rho alpha : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha)
    (hc1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hc2 : 1+2*rho^a ≤ (1+2*alpha*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ)
    (hm : ∀ i, 0 ≤ pair X i i)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i)
    (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    lpNorm p (pair X i) ≤ pair X i i+alpha*(pair X i j+pair X i l) := by
  rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p _ hij hil hjl]
  have hh := signed_majorant hp ha hap hrho hrho1 halpha hc1 hc2 (hm i)
    (hratio i j hij) (hratio i l hil)
  simpa only [abs_of_nonneg (hsign i j hij),abs_of_nonneg (hsign i l hil)] using hh

private theorem frame_weaken {p k A d k' A' d' : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (h : Frame p k A d X) (hk : k' ≤ k) (hA : A ≤ A') (hd : d' ≤ d) :
    Frame p k' A' d' X := by
  have f := frame_linear_data hp X h
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  constructor
  · exact h.sum
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap.trans hA
  · intro i
    exact (mul_le_mul_of_nonneg_right hd (lpNorm_nonneg p (pair X i))).trans (h.main i)
  · exact h.maximal
  · have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
    linarith only [hh,h.linear_failure]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure

private theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

private theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]

private theorem chart_majorant {p k A d a rho alpha beta : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hap : a ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hcorner1 : 1+rho^a ≤ (1+alpha*rho)^a)
    (hcorner2 : 1+2*rho^a ≤ (1+(alpha+beta)*rho)^a)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (signs : Fin 3 → Fin 3 → Bool) (hX : OrderedChart p k A d X orders signs)
    (i : Fin 3)
    (hratio : signedPair X signs i (orders i 1) ≤ rho*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0)+
      alpha*signedPair X signs i (orders i 1)+beta*signedPair X signs i (orders i 2) := by
  obtain ⟨h2,h21,h10⟩ := hX.ordered i
  have h1 : 0 ≤ signedPair X signs i (orders i 1) := h2.trans h21
  have h0 : 0 ≤ signedPair X signs i (orders i 0) := h1.trans h10
  have hh := ordered_majorant (M := signedPair X signs i (orders i 0))
    (u := signedPair X signs i (orders i 1)) (v := signedPair X signs i (orders i 2)) hp ha hap hrho hrho1 halpha hbeta hcorner1 hcorner2 h0
    (by simpa only [abs_of_nonneg h1,abs_of_nonneg h2] using h21)
    (by simpa only [abs_of_nonneg h1] using hratio)
  have he := HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
    (i := orders i 0) (j := orders i 1) (k := orders i 2)
    ((hX.permutation i).1.ne (by decide)) ((hX.permutation i).1.ne (by decide))
    ((hX.permutation i).1.ne (by decide))
  rw [he]
  calc
    _ ≤ signedPair X signs i (orders i 0)+alpha*|signedPair X signs i (orders i 1)|+
        beta*|signedPair X signs i (orders i 2)| := by
      simpa only [abs_signedPair] using hh
    _ = _ := by rw [abs_of_nonneg h1,abs_of_nonneg h2]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

private theorem rational_powers_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a^m*d^n ≤ c^n*b^m) :
    ((a : ℝ)/b)^m ≤ ((c : ℝ)/d)^n := by
  rw [div_pow,div_pow]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_div_iff₀ (pow_pos hb' m) (pow_pos hd' n)).mpr
  exact_mod_cast h

private theorem rectangle_budgets {a lo hi c alpha pl ph : ℝ}
    (hl : lo^a ≤ pl) (hh : hi^a ≤ ph)
    (h00 : 1+2*pl ≤ (c+2*alpha*lo)^a)
    (h10 : 1+ph+pl ≤ (c+alpha*(hi+lo))^a)
    (h11 : 1+2*ph ≤ (c+2*alpha*hi)^a) :
    1+2*lo^a ≤ (c+2*alpha*lo)^a ∧
    1+hi^a+lo^a ≤ (c+alpha*(hi+lo))^a ∧
    1+2*hi^a ≤ (c+2*alpha*hi)^a := by
  constructor
  · linarith only [hl,h00]
  constructor
  · linarith only [hl,hh,h10]
  · linarith only [hh,h11]

private theorem sum_two_bounds {x y X Y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y)
    (hz : X+2*Y ≤ z) : x+2*y ≤ z := by
  linarith only [hx,hy,hz]

private theorem three_bounds {x X : ℝ} (hx : x ≤ X) (hX : 3*X ≤ 1) : x+x+x ≤ 1 := by
  linarith only [hx,hX]

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
private theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

private theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring

private theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

private theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

private theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring

private theorem scalarEnvelopeRoot_lt_one {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    scalarEnvelopeRoot p q < 1 := by
  have hpow : q ^ p < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hq hq1 hp
  have hbase : 0 ≤ (1 + q ^ p) / 2 := by positivity
  have hroot := Real.rpow_lt_rpow hbase (show (1 + q ^ p) / 2 < 1 by linarith)
    (one_div_pos.mpr hp)
  simpa only [Real.one_rpow, scalarEnvelopeRoot] using hroot

private theorem scalarEnvelope_denominator_pos {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hq1 : q < 1) :
    0 < 2 * (1 - scalarEnvelopeRoot p q) := by
  have h := scalarEnvelopeRoot_lt_one hp hq hq1
  linarith

private theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

private theorem normalized_failure_total_lt_one {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) : lpNorm p (x + y + z) < 1 := by
  rw [hlawkaDeficit_eq, tripleGap, hS] at hf
  have hprod := mul_nonneg hK (pairGapSum_nonneg hp x y z)
  linarith

private theorem normalized_failure_ratio_lt_envelope {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    K < scalarEnvelope p (lpNorm p (x + y + z)) := by
  have hp0 := zero_lt_one.trans hp
  have hn := failure_ne_zero hp.le hK x y z hf
  have hq0 := lpNorm_nonneg p (x + y + z)
  have hq1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hden := scalarEnvelope_denominator_pos hp0 hq0 hq1
  have hgap : 2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) ≤
      pairGapSum (lpNorm p) x y z := by
    dsimp only [pairGapSum, pairGap]
    linarith
  have hgap0 : 0 < pairGapSum (lpNorm p) x y z := hden.trans_le hgap
  have hR : K < (1 - lpNorm p (x + y + z)) / pairGapSum (lpNorm p) x y z := by
    rw [lt_div_iff₀ hgap0]
    rw [hlawkaDeficit_eq, tripleGap, hS] at hf
    linarith
  exact hR.trans_le (div_le_div_of_nonneg_left (by linarith) hden hgap)

/-- The envelope hypothesis at `q` confines the normalized total below `q`. -/
private theorem normalized_failure_total_lt_q {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : ι → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    lpNorm p (x + y + z) < q := by
  have hT1 := normalized_failure_total_lt_one hp.le (by linarith) x y z hS hf
  have henv := normalized_failure_ratio_lt_envelope hp hK x y z hS hf
  by_contra hn
  have hle : q ≤ lpNorm p (x + y + z) := le_of_not_gt hn
  have hm := antitoneOn_scalarEnvelope hp.le
    (show q ∈ Set.Ico 0 1 from ⟨hq0.le, hq1⟩)
    (show lpNorm p (x + y + z) ∈ Set.Ico 0 1 from ⟨lpNorm_nonneg p _, hT1⟩) hle
  linarith

end Deficit

/-- Scaled normalization: singleton norms sum to 3, each at most the total,
and the total is below `3q`. -/
private theorem scaled_failure {p K q : ℝ} (hp : 1 < p) (hK : 1 ≤ K)
    (hq0 : 0 < q) (hq1 : q < 1) (henvelope : scalarEnvelope p q < K)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    ∃ x y z : Fin 3 → ℝ, hlawkaDeficit p K x y z < 0 ∧
      lpNorm p x + lpNorm p y + lpNorm p z = 3 ∧
      lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧
      lpNorm p z ≤ lpNorm p (x + y + z) ∧
      lpNorm p (x + y + z) < 3 * q := by
  have hp0 : 0 < p := by linarith
  obtain ⟨x, y, z, hf, hS, hxT, hyT, hzT⟩ := exists_normalized_failure hp0 hK x y z hf
  have hT := normalized_failure_total_lt_q hp hK hq0 hq1 henvelope x y z hS hf
  have h3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  have hsum : (3 : ℝ) • x + (3 : ℝ) • y + (3 : ℝ) • z = (3 : ℝ) • (x + y + z) := by
    rw [smul_add, smul_add]
  refine ⟨(3 : ℝ) • x, (3 : ℝ) • y, (3 : ℝ) • z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlawkaDeficit_smul hp0, h3]
    linarith
  · rw [lpNorm_smul hp0, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, lpNorm_smul hp0, h3]
    linarith
  · rw [hsum, lpNorm_smul hp0, h3]
    linarith


end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
private theorem orient_add (e : Equiv.Perm (Fin 3)) (s x y : Fin 3 → ℝ) :
    orient e s (x + y) = orient e s x + orient e s y := by
  ext i
  exact mul_add _ _ _
private theorem lpNorm_orient (p : ℝ) (e : Equiv.Perm (Fin 3)) (s x : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) : lpNorm p (orient e s x) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ e) := by simp [lpNorm, orient, hs, Real.norm_eq_abs]
    _ = _ := lpNorm_comp_equiv p x e
private theorem hlawkaDeficit_orient (p K : ℝ) (e : Equiv.Perm (Fin 3)) (s x y z : Fin 3 → ℝ)
    (hs : ∀ i, |s i| = 1) :
    hlawkaDeficit p K (orient e s x) (orient e s y) (orient e s z) =
      hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← orient_add, lpNorm_orient p e s _ hs]
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
private theorem norm_le_three_root_max {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ)
    (i : Fin 3) (hi : ∀ j, |x j| ≤ |x i|) :
    lpNorm p x ≤ (3 : ℝ) ^ (1 / p) * |x i| := by
  have hsum : (∑ j, |x j| ^ p) ≤ 3 * |x i| ^ p := by
    calc
      _ ≤ ∑ _ : Fin 3, |x i| ^ p :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hi j) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp.ne', Real.rpow_one] at h
  simpa only [lpNorm, Real.norm_eq_abs] using h
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
private theorem exists_ordered_indices (a : Fin 3 → ℝ) :
    ∃ j k l : Fin 3, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ a k ≤ a l ∧ a l ≤ a j := by
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h02, le_of_not_ge h12⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, le_of_not_ge h02, h01⟩
  · by_cases h02 : a 0 ≤ a 2
    · exact ⟨2, 1, 0, by decide, by decide, by decide, le_of_not_ge h01, h02⟩
    · by_cases h12 : a 1 ≤ a 2
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h12, le_of_not_ge h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, le_of_not_ge h12, le_of_not_ge h01⟩
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

private theorem exists_raw_failure {p q k : ℝ} (hp : 1 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hk : 1 ≤ k)
    (hlinear : k < cyclicConstant p) (henvelope : scalarEnvelope p q < cyclicConstant p)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    ∃ X : Fin 3 → Fin 3 → ℝ, RawFrame p k (3*q) X ∧
      tripleDeficit p (cyclicConstant p) X < 0 := by
  obtain ⟨x,y,z,hf,hS,hxT,hyT,hzT,hTq⟩ :=
    Failure.scaled_failure hp (by linarith) hq0 (by linarith) henvelope x y z hf
  have hG0 := pairGapSum_nonneg hp.le x y z
  have hG : k*pairGapSum (lpNorm p) x y z+lpNorm p (x+y+z) < 3 := by
    have h := hf
    rw [hlawkaDeficit_eq,tripleGap,hS] at h
    have hmul := mul_le_mul_of_nonneg_right hlinear.le hG0
    linarith
  have hfail : lpNorm p (x+y+z)-k*(lpNorm p (y+z)+lpNorm p (x+z)+lpNorm p (x+y)) ≤ 3-6*k := by
    dsimp only [pairGapSum,pairGap] at hG
    nlinarith only [hG,congrArg (fun s : ℝ => k*s) hS]
  refine ⟨![x,y,z],?_,?_⟩
  · constructor
    · simpa [Fin.sum_univ_three] using hS
    · intro i
      fin_cases i
      · simpa [total_eq] using hxT
      · simpa [total_eq] using hyT
      · simpa [total_eq] using hzT
    · simp [total_eq]
      linarith only [hxT,hyT,hzT,hS]
    · simpa [total_eq] using hTq.le
    · simpa [total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using hfail
  · exact hf

private theorem signedPair_choose (X : Fin 3 → Fin 3 → ℝ) (i h : Fin 3) :
    signedPair X (fun i h => decide (0 ≤ pair X i h)) i h = |pair X i h| := by
  by_cases hh : 0 ≤ pair X i h
  · simp [signedPair,signValue,hh,abs_of_nonneg hh]
  · simp [signedPair,signValue,hh,abs_of_neg (lt_of_not_ge hh)]

private theorem exists_ordered_chart {p k A d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hdroot : d*(3 : ℝ)^(1/p) ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ) (hX : RawFrame p k A X) :
    ∃ orders signs, OrderedChart p k A d X orders signs := by
  classical
  have hsort (i : Fin 3) : ∃ o : Fin 3 → Fin 3, Function.Bijective o ∧
      |pair X i (o 2)| ≤ |pair X i (o 1)| ∧ |pair X i (o 1)| ≤ |pair X i (o 0)| := by
    obtain ⟨j,k,l,hjk,hjl,hkl,hlo,hhi⟩ := exists_ordered_indices (fun h => |pair X i h|)
    let o : Fin 3 → Fin 3 := ![j,l,k]
    have hinj : Function.Injective o := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [o,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]
    exact ⟨o,hinj.bijective_of_finite,hlo,hhi⟩
  choose orders hperm hsmall hbig using hsort
  let signs : Fin 3 → Fin 3 → Bool := fun i h => decide (0 ≤ pair X i h)
  refine ⟨orders,signs,hX,hperm,?_,?_⟩
  · intro i
    have hmax (h : Fin 3) : |pair X i h| ≤ |pair X i (orders i 0)| := by
      obtain ⟨j,rfl⟩ := (hperm i).2 h
      fin_cases j
      · exact le_rfl
      · exact hbig i
      · exact (hsmall i).trans (hbig i)
    have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (orders i 0) hmax
    have h1 := mul_le_mul_of_nonneg_left hn hd
    have h2 := mul_le_mul_of_nonneg_right hdroot (abs_nonneg (pair X i (orders i 0)))
    change d*lpNorm p (pair X i) ≤ signedPair X (fun i h => decide (0 ≤ pair X i h)) i (orders i 0)
    rw [signedPair_choose]
    nlinarith only [h1,h2]
  · intro i
    simp only [signs,signedPair_choose]
    exact ⟨abs_nonneg _,hsmall i,hbig i⟩


private theorem total_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) :
    total (transform r c s X) = fun h => signValue (s h)*total X (c h) := by
  ext h
  simp only [total,Finset.sum_apply,transform,← Finset.mul_sum]
  rw [Equiv.sum_comp r (fun j => X j (c h))]

private theorem pair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    pair (transform r c s X) i = fun h => signValue (s h)*pair X (r i) (c h) := by
  ext h
  simp only [pair,Pi.sub_apply,total_transform,transform]
  ring

private theorem norm_transform (p : ℝ) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → ℝ) :
    lpNorm p (fun h => signValue (s h)*x (c h)) = lpNorm p x := by
  calc
    _ = lpNorm p (x ∘ c) := by simp [lpNorm, Real.norm_eq_abs, abs_mul, abs_signValue]
    _ = _ := lpNorm_comp_equiv p x c

private theorem rawFrame_transform {p k A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hX : RawFrame p k A X) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    RawFrame p k A (transform r c s X) := by
  have hr (j : Fin 3) : lpNorm p (transform r c s X j)=lpNorm p (X (r j)) := norm_transform p c s _
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  constructor
  · simp_rw [hr]
    rw [Equiv.sum_comp r (fun j => lpNorm p (X j))]
    exact hX.sum
  · intro j; rw [hr,ht]; exact hX.row_total (r j)
  · rw [ht]; exact hX.total_one
  · rw [ht]; exact hX.total_cap
  · simp_rw [ht,hp]
    rw [Equiv.sum_comp r (fun j => lpNorm p (pair X j))]
    exact hX.linear_failure

private theorem signValue_beq_mul (a b : Bool) : signValue (a==b)*signValue b=signValue a := by
  cases a <;> cases b <;> norm_num [signValue]

private theorem signedPair_transform (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    signedPair (transform r c s X) (fun i h => signs (r i) (c h)==s h) i h =
      signedPair X signs (r i) (c h) := by
  simp only [signedPair,pair_transform]
  rw [← mul_assoc,signValue_beq_mul]

private theorem orderedChart_transform {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs)
    (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    OrderedChart p k A d (transform r c s X)
      (fun i h => c.symm (orders (r i) h)) (fun i h => signs (r i) (c h)==s h) := by
  constructor
  · exact rawFrame_transform hX.raw r c s
  · intro i; exact c.symm.bijective.comp (hX.permutation (r i))
  · intro i
    rw [signedPair_transform,c.apply_symm_apply,pair_transform,norm_transform]
    exact hX.main (r i)
  · intro i
    simp only [signedPair_transform,c.apply_symm_apply]
    exact hX.ordered (r i)



private theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

private theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

private theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide

private theorem normalize_repeated_main (d : Fin 3 → Fin 3) (hd : ¬ Function.Injective d) :
    ∃ ri ci : Fin 6,
      (permutation3 ci).symm (d (permutation3 ri 0)) = 0 ∧
      (permutation3 ci).symm (d (permutation3 ri 1)) = 0 ∧
      ((permutation3 ci).symm (d (permutation3 ri 2)) = 0 ∨
        (permutation3 ci).symm (d (permutation3 ri 2)) = 1) := by
  revert d
  decide


end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
private theorem chart_maximal {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (i h : Fin 3) :
    |pair X i h| ≤ signedPair X signs i (orders i 0) := by
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  obtain ⟨h0,h1,h2⟩ := hX.ordered i
  rw [← abs_signedPair X signs i (orders i j)]
  fin_cases j
  · change |signedPair X signs i (orders i 0)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg ((h0.trans h1).trans h2)]
  · change |signedPair X signs i (orders i 1)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg (h0.trans h1)]
    exact h2
  · change |signedPair X signs i (orders i 2)| ≤ signedPair X signs i (orders i 0)
    rw [abs_of_nonneg h0]
    exact h1.trans h2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

private theorem positive_chart_nonnegative {p k A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true)) :
    ∀ i h, 0 ≤ pair X i h := by
  intro i h
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hh.1.trans hh.2.1).trans hh.2.2
  · exact hh.1.trans hh.2.1
  · exact hh.1

private theorem positive_chart_tailratio {p k A d rho : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hm : ∀ i, orders i 0=i)
    (hbig : ∀ i, pair X i (orders i 1) ≤ rho*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  rw [abs_of_nonneg (positive_chart_nonnegative hX i h)]
  obtain ⟨j,rfl⟩ := (hX.permutation i).2 h
  have hh := hX.ordered i
  simp only [signedPair,signValue,Bool.true_eq,if_true,one_mul] at hh
  fin_cases j
  · exact (hih (hm i).symm).elim
  · exact hbig i
  · exact hh.2.1.trans (hbig i)

private theorem positive_chart_frame {p k k' A d : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    {orders : Fin 3 → Fin 3 → Fin 3}
    (hX : OrderedChart p k A d X orders (fun _ _ => true))
    (hfine : RawFrame p k' A X) (hm : ∀ i, orders i 0=i) :
    Frame p k' A d X := by
  refine ⟨hfine.sum,hfine.row_total,hfine.total_one,hfine.total_cap,?_,?_,hfine.linear_failure⟩
  · intro i
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using hX.main i
  · intro i h
    simpa only [signedPair,signValue,Bool.true_eq,if_true,one_mul,hm] using chart_maximal hX i h

private theorem positive_tailratio_transform_back {rho : ℝ} (r : Equiv.Perm (Fin 3))
    (X : Fin 3 → Fin 3 → ℝ)
    (hh : ∀ i h, i ≠ h → |pair (transform r r (fun _ => true) X) i h| ≤
      rho*pair (transform r r (fun _ => true) X) i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ rho*pair X i i := by
  intro i h hih
  have hne : r.symm i ≠ r.symm h := fun he => hih (r.symm.injective he)
  have hh := hh (r.symm i) (r.symm h) hne
  simpa only [pair_transform,signValue,Bool.true_eq,if_true,one_mul,r.apply_symm_apply] using hh

private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

private theorem first_main_root {p : ℝ} (hp : 4 ≤ p) :
    (37991/50000:ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hcap : (3:ℝ)^(1/4:ℝ) ≤ (50000/37991:ℝ) := by
    have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := (50000/37991:ℝ))
      (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hp)
  nlinarith only [hcap,hmono]

end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
private theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
private theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction
private theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
private theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
private theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
private theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
private theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
private theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
private theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
private theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
private theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
private theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
private theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
private theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

private theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

private theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
private theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
private theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

private theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

private theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

private theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
private theorem lower_support_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1249534509/1250000000 : ℝ)*x 0 + (1977147/1000000000 : ℝ)*x 1 + (1977147/1000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1249534509/1250000000 : ℝ), (1977147/1000000000 : ℝ), (1977147/1000000000 : ℝ)] ![(3998014109121/4000000000000 : ℝ), (24823629971/100000000000000 : ℝ), (24823629971/100000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
private theorem scalar_lower_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) :
    (73355403/50000000 : ℝ) < cyclicConstant p := by
  have htpow : (187215817/250000000 : ℝ) ^ (4 : ℝ) ≤ (628984742767873/2000000000000000 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (187215817/250000000 : ℝ)) (X := (628984742767873/2000000000000000 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hAU : (4628984742767873/2000000000000000 : ℝ) ≤ (12334283843055903/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (12334283843055903/10000000000000000 : ℝ)) (X := (4628984742767873/2000000000000000 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hCU : (3 : ℝ) ^ (1/4 : ℝ) ≤ (526429605180997/400000000000000 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (3 : ℝ)) (X := (526429605180997/400000000000000 : ℝ)) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : cyclicA p (187215817/250000000 : ℝ) ≤ (12334283843055903/10000000000000000 : ℝ) := by
    apply cyclicA_cap_from_power (a := (4 : ℝ)) (by linarith) (by norm_num) hpa
      (by norm_num) (by norm_num) (by norm_num)
    linarith only [htpow,hAU]
  have hC : (3 : ℝ)^(1/p) ≤ (526429605180997/400000000000000 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < (4 : ℝ)) hpa)
    exact h.trans hCU
  have hB : (250031035359065901/125000000000000000 : ℝ) ≤ cyclicB p (187215817/250000000 : ℝ) := by
    have h := lower_support_w1000 p hpa hpb ![2,1-(187215817/250000000 : ℝ),1-(187215817/250000000 : ℝ)]
    change (1249534509/1250000000 : ℝ)*2+(1977147/1000000000 : ℝ)*(1-(187215817/250000000 : ℝ))+(1977147/1000000000 : ℝ)*(1-(187215817/250000000 : ℝ)) ≤ lpNorm p ![2,1-(187215817/250000000 : ℝ),1-(187215817/250000000 : ℝ)] at h
    rw [cyclicB_eq_norm]
    norm_num at h ⊢
    linarith only [h]
  exact cyclicConstant_lower_from_bounds (by linarith) (by norm_num) (by norm_num)
    hA hC hB (by norm_num)
private theorem upper_support_w1000_0 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1096691579/5000000000 : ℝ)*x 0 + (2672809437/5000000000 : ℝ)*x 1 + (2672809437/5000000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1096691579/5000000000 : ℝ), (2672809437/5000000000 : ℝ), (2672809437/5000000000 : ℝ)] ![(82680246779/625000000000 : ℝ), (10846395063237/25000000000000 : ℝ), (10846395063237/25000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
private theorem ratio_upper_w1000_0 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (1/2 : ℝ) ≤ t) (hthi : t ≤ (1 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1/2 : ℝ) ^ (4 : ℝ) ≤ (1/16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (1/16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (129/8 : ℝ) ≤ (20038948577837743/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (20038948577837743/10000000000000000 : ℝ)) (X := (129/8 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (1096691579/5000000000 : ℝ)*t+(2672809437/2500000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_0 p hpa hpb ![t,1,1]
    change (1096691579/5000000000 : ℝ)*t+(2672809437/5000000000 : ℝ)*1+(2672809437/5000000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (20038948577837743/10000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1/2 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
private theorem upper_support_w1000_1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (1096691579/2500000000 : ℝ)*x 0 + (1096691579/2500000000 : ℝ)*x 1 + (1096691579/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(1096691579/2500000000 : ℝ), (1096691579/2500000000 : ℝ), (1096691579/2500000000 : ℝ)] ![(1041666666369/3125000000000 : ℝ), (1041666666369/3125000000000 : ℝ), (1041666666369/3125000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
private theorem ratio_upper_w1000_1 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (1 : ℝ) ≤ t) (hthi : t ≤ (3/2 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1/2 : ℝ) ^ (4 : ℝ) ≤ (1/16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1/2 : ℝ)) (X := (1/16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (129/8 : ℝ) ≤ (20038948577837743/10000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (20038948577837743/10000000000000000 : ℝ)) (X := (129/8 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (1096691579/2500000000 : ℝ)*t+(1096691579/1250000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_1 p hpa hpb ![t,1,1]
    change (1096691579/2500000000 : ℝ)*t+(1096691579/2500000000 : ℝ)*1+(1096691579/2500000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (20038948577837743/10000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1/2 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
private theorem upper_support_w1000_2 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) (x : Fin 3 → ℝ) :
    (7790561863/10000000000 : ℝ)*x 0 + (576964417/2500000000 : ℝ)*x 1 + (576964417/2500000000 : ℝ)*x 2 ≤ lpNorm p x := by
  have h := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
    (p := p) (b := (8193/2048 : ℝ)) 8193 6145 (by norm_num)
    (by linarith) (by norm_num) hpb (by norm_num) ![(7790561863/10000000000 : ℝ), (576964417/2500000000 : ℝ), (576964417/2500000000 : ℝ)] ![(71685434601031/100000000000000 : ℝ), (1415728268957/10000000000000 : ℝ), (1415728268957/10000000000000 : ℝ)] x
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ,add_assoc] using h
private theorem ratio_upper_w1000_2 (p t : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (htlo : (3/2 : ℝ) ≤ t) (hthi : t ≤ (2 : ℝ)) : cyclicRatio p t ≤ (3/2 : ℝ) := by
  have hCL : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ) ^ (2048/8193 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (3 : ℝ)) (X := (658014947541/500000000000 : ℝ)) (by norm_num) 2048 8193 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hHpow : (1 : ℝ) ^ (4 : ℝ) ≤ (1 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (1 : ℝ)) (X := (1 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hTwopow : (2 : ℝ) ^ (4 : ℝ) ≤ (16 : ℝ) := by
    have h := rpow_le_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hBU : (18 : ℝ) ≤ (10298835719535589/5000000000000000 : ℝ) ^ (4 : ℝ) := by
    have h := le_rpow_of_pow_le (x := (10298835719535589/5000000000000000 : ℝ)) (X := (18 : ℝ)) (by norm_num) 4 1 (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  have hA : (7790561863/10000000000 : ℝ)*t+(576964417/1250000000 : ℝ) ≤ cyclicA p t := by
    have h := upper_support_w1000_2 p hpa hpb ![t,1,1]
    change (7790561863/10000000000 : ℝ)*t+(576964417/2500000000 : ℝ)*1+(576964417/2500000000 : ℝ)*1 ≤ lpNorm p ![t,1,1] at h
    rw [cyclicA_eq_norm (by linarith : 0 ≤ t)]
    norm_num at h ⊢
    linarith only [h]
  have hC : (658014947541/500000000000 : ℝ) ≤ (3 : ℝ)^(1/p) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hpb)
    exact hCL.trans (by norm_num at h ⊢; exact h)
  have hB : cyclicB p t ≤ (10298835719535589/5000000000000000 : ℝ) := by
    apply cyclicB_cap_from_power (a := (4 : ℝ)) (H := (1 : ℝ))
      (by linarith) (by norm_num) hpa (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · linarith only [hHpow,hTwopow,hBU]
  apply cyclicRatio_upper_from_affine (by linarith) ⟨by linarith,by linarith⟩ (by norm_num) hA hC hB
  norm_num
  linarith only [htlo,hthi]
private theorem scalar_upper_w1000 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ)) : cyclicConstant p ≤ (3/2 : ℝ) := by
  apply cyclicConstant_upper_of_ratios (by linarith)
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact ratio_upper_w1000_0 p t hpa hpb ht.1 ht1
  by_cases ht2 : t ≤ 3/2
  · exact ratio_upper_w1000_1 p t hpa hpb (by linarith) ht2
  exact ratio_upper_w1000_2 p t hpa hpb (by linarith) ht.2
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

private theorem rows_norm_cap_real {p a ell u v w U : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hell : 0 ≤ ell) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hU : 0 < U) (huU : u ≤ U) (hwU : w ≤ U)
    (hbudget : (u/U)^a+2*(w/U)^a ≤ 1)
    (X : Fin 3 → Fin 3 → ℝ)
    (hbox : ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell
      else v ≤ X j i ∧ X j i ≤ w) : ∀ j, lpNorm p (X j) ≤ U := by
  intro j
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hU.le
    (fun i => if j=i then u/U else w/U) (X j)
  · intro i;split_ifs <;> positivity
  · intro i;split_ifs
    · exact (div_le_one hU).mpr huU
    · exact (div_le_one hU).mpr hwU
  · intro i
    have hb := hbox j i
    by_cases hji : j=i
    · simp only [if_pos hji] at hb ⊢
      rw [mul_div_cancel₀ _ hU.ne']
      exact abs_le.mpr ⟨hb.1,by linarith [hb.2]⟩
    · simp only [if_neg hji] at hb ⊢
      rw [mul_div_cancel₀ _ hU.ne']
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
  · fin_cases j <;> norm_num [Fin.sum_univ_three,Fin.ext_iff] <;> nlinarith only [hbudget]

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

private theorem positive_box_w1000 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (8193/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73355403/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    ∀ j i, if j = i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(7399/12500 : ℝ)
      else (39681/50000 : ℝ) ≤ X j i ∧ X j i ≤ (207/250 : ℝ) := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1000_s0 p A d hA hpa hpb X hX hsign
    hratio (by simpa using hsign)
  have h1 := rectangle_w1000_s1 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h0 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h0 i j hij).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1000_s2 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h1 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h1 i j hij).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_w1000_s3 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h2 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h2 i j hij).1; nlinarith only [hh,hmain i])
  have h4 := rectangle_w1000_s4 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h3 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h3 i j hij).1; nlinarith only [hh,hmain i])
  have h5 := rectangle_w1000_s5 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h4 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h4 i j hij).1; nlinarith only [hh,hmain i])
  have h6 := rectangle_w1000_s6 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h5 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h5 i j hij).1; nlinarith only [hh,hmain i])
  have h7 := rectangle_w1000_s7 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h6 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h6 i j hij).1; nlinarith only [hh,hmain i])
  have h8 := rectangle_w1000_s8 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h7 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h7 i j hij).1; nlinarith only [hh,hmain i])
  have h9 := rectangle_w1000_s9 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h8 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h8 i j hij).1; nlinarith only [hh,hmain i])
  have h10 := rectangle_w1000_box p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h9 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h9 i j hij).1; nlinarith only [hh,hmain i])

  exact h10

end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section




private theorem rawFrame_four_oriented (X : Matrix3) (hr : RawFrame 4 frameK frameA X) :
    orientedBox X := by
  have hc := rawFrame_weaken_k (by norm_num : (1:ℝ) ≤ 4) hr
    (by norm_num [frameK] : (3667/2500:ℝ) ≤ frameK)
  obtain ⟨orders, signs, hchart⟩ := exists_ordered_chart (by norm_num : (0:ℝ) < 4)
    (by norm_num : (0:ℝ) ≤ 37991/50000) (first_main_root (le_refl 4)) X hc
  have hinj := ordered_main_injective 4 (le_refl 4) (by norm_num) X orders signs hchart
  let c : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i => orders i 0) hinj.bijective_of_finite
  let s : Fin 3 → Bool := fun h => signs 0 (c h)
  let Y := transform (Equiv.refl (Fin 3)) c s X
  have hh := orderedChart_transform hchart (Equiv.refl (Fin 3)) c s
  have hm (i : Fin 3) : c.symm (orders i 0) = i := c.symm_apply_apply i
  have hfirst (h : Fin 3) : (signs 0 (c h) == s h) = true := by simp [s]
  have hs := distinct_chart_positive 4 (le_refl 4) (by norm_num) Y _ _ hh hfirst hm
  rw [hs] at hh
  have hframe := positive_chart_frame hh (rawFrame_transform hr (Equiv.refl (Fin 3)) c s) hm
  have hratio := positive_chart_ratio 4 (le_refl 4) (by norm_num) Y _ hh hm
  have hb := positive_box_w1000 4 frameA (37991/50000) (by norm_num [frameA])
    (le_refl 4) (by norm_num) Y hframe (fun i h _ => positive_chart_nonnegative hh i h) hratio
  refine ⟨c, s, fun j i => ?_⟩
  have hij := hb j i
  change if j=i then -u < Y j i ∧ Y j i < -ell else v < Y j i ∧ Y j i < w
  split_ifs at hij ⊢ <;> constructor <;> norm_num [u,ell,v,w] <;> linarith only [hij.1,hij.2]

private theorem enlargedBox_nonnegative {p : ℝ} (hp : nearMin ≤ p)
    (hKlo : frameK < cyclicConstant p) (hKhi : cyclicConstant p ≤ 151/100)
    (X : Matrix3) (hX : enlargedBox X) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  change (79/20:ℝ) ≤ p at hp
  change (73355403/50000000:ℝ) < cyclicConstant p at hKlo
  have hbox : ∀ j i, if j=i then -u ≤ X j i ∧ X j i ≤ -ell else v ≤ X j i ∧ X j i ≤ w := by
    intro j i
    have h := hX j i
    split_ifs at h ⊢ <;> exact ⟨h.1.le,h.2.le⟩
  have hpow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^79 ≤ y^20) : x^nearMin ≤ y := by
    exact rpow_le_of_pow_le hx hy 79 20 (by norm_num) h
  have hdiag := hpow (1556/2575) (137/1000) (by norm_num) (by norm_num) (by norm_num)
  have hoffdiag := hpow (4141/5150) (423/1000) (by norm_num) (by norm_num) (by norm_num)
  have htotpow := hpow (5323/7050) (33/100) (by norm_num) (by norm_num) (by norm_num)
  have hrows := rows_norm_cap_real (a := nearMin) (U := (103/100:ℝ))
    (by linarith only [hp]) (by norm_num [nearMin]) hp
    (by norm_num [ell] : 0 ≤ ell) (by norm_num [u] : 0 ≤ u)
    (by norm_num [v] : 0 ≤ v) (by norm_num [w] : 0 ≤ w)
    (by norm_num) (by norm_num [u]) (by norm_num [w])
    (show (u/(103/100))^nearMin+2*(w/(103/100))^nearMin ≤ 1 by
      norm_num [u,w] at hdiag hoffdiag ⊢
      linarith only [hdiag,hoffdiag]) X hbox
  have coord (i : Fin 3) : |(X 0+X 1+X 2) i| ≤ (5323/5000:ℝ) := by
    have h0 := hbox 0 i
    have h1 := hbox 1 i
    have h2 := hbox 2 i
    fin_cases i <;> norm_num [Fin.ext_iff, u, ell, v, w] at h0 h1 h2 ⊢ <;>
      apply abs_le.mpr <;> constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  have htotal : lpNorm p (X 0+X 1+X 2) ≤ (141/100:ℝ) := by
    apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (by linarith only [hp])
      (a := nearMin) (by norm_num [nearMin]) hp (by norm_num : (0 : ℝ) ≤ 141/100)
      (fun _ : Fin 3 => (5323/7050:ℝ)) (X 0+X 1+X 2)
    · intro i; norm_num
    · intro i; norm_num
    · intro i; norm_num; exact coord i
    · norm_num [Fin.sum_univ_three] at htotpow ⊢ <;> linarith only [htotpow]
  have hpairs : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 2*v ≤ X j i+X k i := by
    intro i j k hij hik _
    have h1 := hbox j i
    have h2 := hbox k i
    simp only [if_neg hij.symm] at h1
    simp only [if_neg hik.symm] at h2
    linarith only [h1.1,h2.1]
  have hoff : 6*v ≤ X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1 := by
    have h01 := hbox 0 1; have h02 := hbox 0 2
    have h10 := hbox 1 0; have h12 := hbox 1 2
    have h20 := hbox 2 0; have h21 := hbox 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    change 6*(1587/2000:ℝ) ≤ X 0 1+X 0 2+X 1 0+X 1 2+X 2 0+X 2 1
    linarith only [h01.1,h02.1,h10.1,h12.1,h20.1,h21.1]
  have htail (x y : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (h : x^39 ≤ y^20) :
      x^(p-2) ≤ y := by
    have ha := Real.rpow_le_rpow_of_exponent_ge' hx hx₁
      (by norm_num : (0:ℝ) ≤ 39/20) (by linarith only [hp] : (39/20:ℝ) ≤ p-2)
    exact ha.trans (rpow_le_of_pow_le hx hy 39 20 (by norm_num) h)
  have hrT := htail (555540/2551367) (52/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrC := htail (405820/1565311) (72/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNT : (7432276408667356546664/402171062978759765625:ℝ)*(555540/2551367:ℝ)^(p-2) ≤ 1 := by
    linarith only [hrT]
  have hNC : (40684662443970514828718967916117/1610174430652679892080437500000:ℝ)*
      (405820/1565311:ℝ)^(p-2) ≤ 2*(36/25:ℝ)-1 := by
    linarith only [hrC]
  apply nonnegative_of_split_curvature_margins (p := p) (Klo := (36/25:ℝ)) (Khi := (151/100:ℝ))
    (ell := ell) (u := u) (v := v) (w := w) (U := (103/100:ℝ)) (A := (141/100:ℝ))
    (J := 2*v) (W0 := 6*v) (m := ell) (M := w) (r := (11/16:ℝ)) (R := (91/125:ℝ))
    (L := 2*v) (s := (4823/5000:ℝ)) (t := (5323/5000:ℝ)) (eta := (591/2500:ℝ))
    (eps1 := (1433/500:ℝ)) (eps2 := (117/200:ℝ))
    (gT := (2094483981588659024/152049551220703125:ℝ))
    (gC := (2615872336139041652974922389/101460266581769369381250000:ℝ))
    (by linarith only [hp]) (by linarith only [hKlo]) (by linarith only [hKlo]) hKhi
  all_goals first
    | exact hbox
    | exact hrows
    | exact htotal
    | exact hpairs
    | exact hoff
    | (norm_num [ell,u,v,w] at hNT ⊢; exact hNT)
    | (norm_num [ell,u,v,w] at hNC ⊢; exact hNC)
    | norm_num [ell,u,v,w]

end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section


private theorem near_four_lp_lower {p : ℝ} (hp : 1 ≤ p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm 4 X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX, lpNorm_zero (show 0 < p by linarith), lpNorm_zero (show (0:ℝ) < 4 by norm_num)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (by norm_num) hp₀.le hp4 hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem near_four_lp_factor {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm p X ≤ (3:ℝ)^(1/p-1/4) * lpNorm 4 X := by
  let a (i : Fin 3) := ‖X i‖ ^ (4:ℝ)
  let A := ∑ i : Fin 3, a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hJ := (Real.concaveOn_rpow (p := p/4) (by positivity) (by linarith)).le_map_sum
    (t := (Finset.univ : Finset (Fin 3))) (w := fun _ => (1/3:ℝ)) (p := a)
    (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_three])
    (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have heq (i : Fin 3) : a i ^ (p/4) = ‖X i‖ ^ p := by
    dsimp [a]
    rw [← Real.rpow_mul (abs_nonneg (X i))]
    congr 1
    ring
  simp_rw [smul_eq_mul, heq, ← Finset.mul_sum] at hJ
  have hJ' : ∑ i : Fin 3, ‖X i‖^p ≤ 3 * ((1/3:ℝ)*A)^(p/4) := by
    change (1/3:ℝ)*(∑ i : Fin 3, ‖X i‖^p) ≤ ((1/3:ℝ)*A)^(p/4) at hJ
    linarith only [hJ]
  unfold lpNorm
  refine (Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => by positivity)) hJ' (by positivity)).trans_eq ?_
  change (3 * ((1/3:ℝ)*A)^(p/4))^(1/p) = 3^(1/p-1/4)*A^(1/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (show 0 ≤ (1/3:ℝ)*A by positivity)]
  have hexp : (p/4)*(1/p) = 1/4 := by field_simp
  rw [hexp, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/3) hA, ← mul_assoc,
    show (1/3:ℝ) = 3⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  rfl

private theorem near_four_lp {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) (X : Fin 3 → ℝ) :
    lpNorm 4 X ≤ lpNorm p X ∧ lpNorm p X ≤ (1+normError) * lpNorm 4 X := by
  change (39999999/10000000:ℝ) ≤ p at hp
  have hp0 : 0 < p := by linarith
  refine ⟨near_four_lp_lower (by linarith) hp4 _, (near_four_lp_factor hp0 hp4 _).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (lpNorm_nonneg _ _)
  let z := 1/p - (1/4:ℝ)
  have hz0 : 0 ≤ z := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hp4)
  have hz₁ : z ≤ 1/100000000 := by
    have h : 1/p ≤ (1/4+1/100000000:ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
    dsimp [z]
    linarith only [h]
  have hj := (convexOn_rpow_left (by norm_num : (0:ℝ)<3)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) (show 0 ≤ 1-z by linarith only [hz₁]) hz0
    (by ring : 1-z+z=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.rpow_zero,Real.rpow_one] at hj
  change (3:ℝ)^z ≤ 1+(1/50000000:ℝ)
  exact hj.trans (by linarith only [hz₁])

private theorem near_four_envelope_root {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot 4 q := by
  have hj := (Real.concaveOn_rpow (p := p/4) (by positivity) (by linarith)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(4:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (4:ℝ)*(p/4)=p := by ring
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(4:ℝ))/2)^(p/4) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(4:ℝ))/2 = (1/2:ℝ)+1/2*q^(4:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(4:ℝ))/2 by positivity)] at hh
  have ht : (p/4)*(1/p)=1/4 := by field_simp
  rwa [ht] at hh

private theorem frame_root_bound : scalarEnvelopeRoot 4 frameQ ≤ (21757/25000:ℝ) := by
  have h := rpow_le_of_pow_le (x := (1+frameQ^4)/2) (X := (21757/25000:ℝ))
    (by norm_num [frameQ]) (by norm_num) 1 4 (by norm_num) (by norm_num [frameQ])
  simpa [scalarEnvelopeRoot,Real.rpow_natCast] using h

private theorem near_four_envelope_bound {p : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) :
    scalarEnvelope p frameQ < frameK := by
  have hr := (near_four_envelope_root hp hp4 (by norm_num : 0 ≤ frameQ)).trans frame_root_bound
  have hd : 0 < 2*(1-scalarEnvelopeRoot p frameQ) := by linarith only [hr]
  unfold scalarEnvelope
  apply (div_lt_iff₀ hd).mpr
  change 1-(12389/20000:ℝ) < (73355403/50000000:ℝ)* (2*(1-scalarEnvelopeRoot p frameQ))
  linarith only [hr]

private theorem one_quarter_le_gap {p K : ℝ} (hp : 1 < p) (hp4 : p ≤ 4)
    (hK : frameK ≤ K) (x y z : Fin 3 → ℝ)
    (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p K x y z < 0) :
    (1/4:ℝ) ≤ pairGapSum (lpNorm p) x y z := by
  have hK₁ : (1:ℝ) ≤ K := (by norm_num : 1 ≤ frameK).trans hK
  have h0p : 0 < p := by linarith
  have hT := Failure.normalized_failure_total_lt_q hp hK₁ (by norm_num : (0:ℝ) < frameQ)
    (by norm_num) ((near_four_envelope_bound h0p hp4).trans_le hK) x y z hS hf
  have hn := Failure.failure_ne_zero hp.le hK₁ x y z hf
  have hP := normalized_pair_sum_le hp x y z hn.1 hn.2.1 hn.2.2 hS
  have hr : scalarEnvelopeRoot p (lpNorm p (x+y+z)) ≤ scalarEnvelopeRoot p frameQ := by
    unfold scalarEnvelopeRoot
    exact Real.rpow_le_rpow (by
      have h := Real.rpow_nonneg (lpNorm_nonneg p (x+y+z)) p
      linarith only [h]) (by
      have h := Real.rpow_le_rpow (lpNorm_nonneg p _) hT.le h0p.le
      linarith only [h]) (one_div_nonneg.mpr h0p.le)
  have hb := (hr.trans (near_four_envelope_root h0p hp4 (by norm_num : 0 ≤ frameQ))).trans frame_root_bound
  unfold pairGapSum pairGap
  linarith only [hP,hb,hS]

private theorem rpow_three_upper : (3:ℝ)^(1/4:ℝ) ≤ (1316074012953/1000000000000:ℝ) := by
  have h := rpow_le_of_pow_le (x := (3:ℝ)) (X := 1316074012953/1000000000000)
    (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  simpa using h

private theorem near_four_cyclic_power {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    (3:ℝ)^(1/4:ℝ) ≤ (3:ℝ)^(1/p) ∧ (3:ℝ)^(1/p) ≤ (1+normError)*(3:ℝ)^(1/4:ℝ) := by
  have h₁ := lpNorm_const (ι := Fin 3) (p := p)
    ((by norm_num : 0 < explicitCutoff).trans_le hp) (1:ℝ)
  have h₄ := lpNorm_const (ι := Fin 3) (p := 4) (by norm_num) (1:ℝ)
  norm_num at h₁ h₄
  simpa only [h₁,h₄,one_div] using near_four_lp hp hp4 (fun _ => 1)

private theorem near_four_cyclic_lower {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    frameK + 1/1000000 < cyclicConstant p := by
  let t : ℝ := 187215817/250000000
  have hp₁ : 1 < p := (by norm_num : 1 < explicitCutoff).trans_le hp
  have ht₀ : 0 ≤ t := by norm_num [t]
  have hA : cyclicA 4 t ≤ (1233428384306/1000000000000:ℝ) := by
    unfold cyclicA
    have h := rpow_le_of_pow_le (x := t^4+2) (X := (1233428384306/1000000000000:ℝ))
      (by norm_num [t]) (by norm_num) 1 4 (by norm_num) (by norm_num [t])
    convert h using 1 <;> norm_num [Real.rpow_natCast]
  have hB : (2000248565019/1000000000000:ℝ) ≤ cyclicB 4 t := by
    unfold cyclicB
    have h := le_rpow_of_pow_le (X := (2000248565019/1000000000000:ℝ)) (x := 2*|1-t|^4+2^4)
      (by norm_num) 1 4 (by norm_num) (by norm_num [t])
    convert h using 1 <;> norm_num [Real.rpow_natCast]
  have ha := (near_four_lp hp hp4 ![t,1,1]).2
  rw [← cyclicA_eq_norm ht₀, ← cyclicA_eq_norm ht₀] at ha
  have hb := (near_four_lp hp hp4 ![2,1-t,1-t]).1
  rw [← cyclicB_eq_norm 4 t, ← cyclicB_eq_norm p t] at hb
  refine cyclicConstant_lower_from_bounds hp₁ (show t ∈ Set.Icc (1/2:ℝ) 2 by norm_num [t])
    (by norm_num) (AU := (1+normError)*(1233428384306/1000000000000:ℝ))
    (CU := (1+normError)*(1316074012953/1000000000000:ℝ))
    (BL := (2000248565019/1000000000000:ℝ)) ?_ ?_ (hB.trans hb) ?_
  · exact ha.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  · exact (near_four_cyclic_power hp hp4).2.trans (mul_le_mul_of_nonneg_left rpow_three_upper (by norm_num))
  · norm_num [frameK,normError,t]

private theorem near_four_cyclic_upper {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    cyclicConstant p ≤ (151/100:ℝ) := by
  have hp₁ : 1 < p := (by norm_num : 1 < explicitCutoff).trans_le hp
  apply cyclicConstant_upper_of_ratios hp₁
  intro t ht
  have ht₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans ht.1
  have ht₂ : 0 ≤ 2-t := sub_nonneg.mpr ht.2
  have h₄ := (cyclicRatio_le_constant (by norm_num : (1:ℝ)<4) ht).trans
    (scalar_upper_w1000 4 (le_refl _) (by norm_num))
  have hd := cyclic_denominator_pos hp₁ ht₀
  have hd₄ := cyclic_denominator_pos (by norm_num : (1:ℝ)<4) ht₀
  rw [cyclicRatio,abs_of_nonneg ht₂,div_le_iff₀ hd₄] at h₄
  rw [cyclicRatio,abs_of_nonneg ht₂,div_le_iff₀ hd]
  have ha := (near_four_lp hp hp4 ![t,1,1]).1
  rw [← cyclicA_eq_norm ht₀, ← cyclicA_eq_norm ht₀] at ha
  have hb := (near_four_lp hp hp4 ![2,1-t,1-t]).2
  rw [← cyclicB_eq_norm p t, ← cyclicB_eq_norm 4 t] at hb
  have hc := mul_le_mul_of_nonneg_right (near_four_cyclic_power hp hp4).1 ht₂
  have hAL : (119/100:ℝ) ≤ cyclicA 4 t := by
    have hpow := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) ht.1 (by norm_num : (0:ℝ) ≤ 4)
    have hsmall := le_rpow_of_pow_le (X := (119/100:ℝ)) (x := (33/16:ℝ))
      (by norm_num) 1 4 (by norm_num) (by norm_num)
    have hsmall' : (119/100:ℝ) ≤ (33/16:ℝ)^(1/4:ℝ) := by
      convert hsmall using 1 <;> norm_num
    unfold cyclicA
    apply hsmall'.trans
    apply Real.rpow_le_rpow (show 0 ≤ (33/16:ℝ) by norm_num) _ (show 0 ≤ (1/4:ℝ) by norm_num)
    norm_num [Real.rpow_natCast] at hpow ⊢
    linarith only [hpow]
  have hBU : cyclicB 4 t ≤ (21/10:ℝ) := by
    apply cyclicB_cap_from_power (a := 4) (H := 1) (by norm_num) (by norm_num) (le_refl _)
      (by norm_num) (by norm_num) (by norm_num)
    · exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    · norm_num [Real.rpow_natCast]
  norm_num [normError] at hb
  linarith only [h₄,ha,hb,hc,hAL,hBU]

private theorem failure_transfers_to_four {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hS : lpNorm p x + lpNorm p y + lpNorm p z = 1)
    (hf : hlawkaDeficit p (cyclicConstant p) x y z < 0) :
    hlawkaDeficit 4 frameK x y z < 0 := by
  have hp₁ := (by norm_num : (1:ℝ) < explicitCutoff).trans_le hp
  have hK := near_four_cyclic_lower hp hp4
  have hK' : 0 ≤ frameK := by norm_num
  have hgap := one_quarter_le_gap hp₁ hp4 (x := x) (y := y) (z := z)
    (show frameK ≤ cyclicConstant p by
      exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/1000000)).trans hK.le) hS hf
  have hgap₀ : 0 ≤ pairGapSum (lpNorm p) x y z := by linarith only [hgap]
  have hq : (1/1000000:ℝ) ≤ cyclicConstant p-frameK := by linarith only [hK]
  have hprod : (1/4000000:ℝ) ≤ (cyclicConstant p-frameK)*pairGapSum (lpNorm p) x y z := by
    calc
      _ = (1/1000000:ℝ)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul hq hgap (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/1000000).trans hq)
  have hfp : hlawkaDeficit p frameK x y z < -(1/4000000:ℝ) := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq] at hf ⊢
    nlinarith only [hf,hprod]
  have hSdiff : lpNorm 4 x + lpNorm 4 y + lpNorm 4 z ≤ lpNorm p x + lpNorm p y + lpNorm p z := by
    linarith only [(near_four_lp hp hp4 x).1,(near_four_lp hp hp4 y).1,(near_four_lp hp hp4 z).1]
  have hSdelta := mul_le_mul_of_nonneg_left hSdiff (show 0 ≤ 2*frameK-1 by norm_num)
  have hT := (near_four_lp hp hp4 (x+y+z)).1
  let P4 := lpNorm 4 (x+y)+lpNorm 4 (x+z)+lpNorm 4 (y+z)
  let Pp := lpNorm p (x+y)+lpNorm p (x+z)+lpNorm p (y+z)
  have hP4 : P4 ≤ 2 := by
    have hxy := (near_four_lp hp hp4 (x+y)).1.trans (lpNorm_add hp₁.le x y)
    have hxz := (near_four_lp hp hp4 (x+z)).1.trans (lpNorm_add hp₁.le x z)
    have hyz := (near_four_lp hp hp4 (y+z)).1.trans (lpNorm_add hp₁.le y z)
    dsimp [P4]
    linarith only [hxy,hxz,hyz,hS]
  have hPc : Pp ≤ (1+normError)*P4 := by
    dsimp [Pp,P4]
    linarith only [(near_four_lp hp hp4 (x+y)).2,(near_four_lp hp hp4 (x+z)).2,
      (near_four_lp hp hp4 (y+z)).2]
  have hPdiff : Pp-P4 ≤ normError*2 := by
    have hh := mul_le_mul_of_nonneg_left hP4 (show 0 ≤ normError by norm_num)
    linarith only [hh,hPc]
  have hPd := mul_le_mul_of_nonneg_left hPdiff hK'
  have hnum : frameK*(normError*2) < (1/4000000:ℝ) := by norm_num
  dsimp [Pp,P4] at hPd
  unfold hlawkaDeficit at hfp ⊢
  norm_num [frameK,normError] at hSdelta hPd hnum hfp ⊢
  linarith only [hSdelta,hT,hPd,hnum,hfp]

private theorem fixed_four_failure_into_box (x y z : Fin 3 → ℝ)
    (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hx : lpNorm 4 x ≤ lpNorm 4 (x+y+z)) (hy : lpNorm 4 y ≤ lpNorm 4 (x+y+z))
    (hz : lpNorm 4 z ≤ lpNorm 4 (x+y+z)) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool,
      enlargedBox (transform (Equiv.refl (Fin 3)) c s ![r • x,r • y,r • z]) := by
  have hK : 1 ≤ frameK := by norm_num
  have hp : (0:ℝ) < 4 := by norm_num
  have hnx := (Failure.failure_ne_zero (by norm_num : (1:ℝ) ≤ 4) hK x y z hf).1
  let S := lpNorm 4 x + lpNorm 4 y + lpNorm 4 z
  have hS : 0 < S := by
    dsimp [S]
    linarith only [lpNorm_pos hp hnx,lpNorm_nonneg 4 y,lpNorm_nonneg 4 z]
  let r := 1/S
  have hr : 0 < r := one_div_pos.mpr hS
  have hrS : r*S=1 := by dsimp [r]; field_simp
  have hSmul (c : ℝ) : c • x + c • y + c • z = c • (x+y+z) := by
    rw [smul_add,smul_add]
  have h1S : lpNorm 4 (r • x)+lpNorm 4 (r • y)+lpNorm 4 (r • z)=1 := by
    simp only [lpNorm_smul hp,abs_of_pos hr]
    simpa only [S, mul_add] using hrS
  have h1f : hlawkaDeficit 4 frameK (r • x) (r • y) (r • z) < 0 := by
    rw [Failure.hlawkaDeficit_smul hp, abs_of_pos hr]
    exact mul_neg_of_pos_of_neg hr hf
  have ht := Failure.normalized_failure_total_lt_q (by norm_num : (1:ℝ) < 4) hK
    (by norm_num : 0 < frameQ) (by norm_num) (near_four_envelope_bound hp (le_refl _))
    _ _ _ h1S h1f
  rw [hSmul,lpNorm_smul hp,abs_of_pos hr] at ht
  let R := 3*r
  have hR : 0 < R := by dsimp [R]; positivity
  have hRS : R*S=3 := by dsimp [R]; rw [mul_assoc,hrS,mul_one]
  let X : Matrix3 := ![R • x,R • y,R • z]
  have h3S : lpNorm 4 (R • x)+lpNorm 4 (R • y)+lpNorm 4 (R • z)=3 := by
    simp only [lpNorm_smul hp,abs_of_pos hR]
    simpa only [S, mul_add] using hRS
  have h3f : hlawkaDeficit 4 frameK (R • x) (R • y) (R • z) < 0 := by
    rw [Failure.hlawkaDeficit_smul hp,abs_of_pos hR]
    exact mul_neg_of_pos_of_neg hR hf
  have h3x : lpNorm 4 (R • x) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hx hR.le
  have h3y : lpNorm 4 (R • y) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hy hR.le
  have h3z : lpNorm 4 (R • z) ≤ lpNorm 4 (R • x+R • y+R • z) := by
    rw [hSmul,lpNorm_smul hp,lpNorm_smul hp,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hz hR.le
  have h3t : lpNorm 4 (R • x+R • y+R • z) ≤ frameA := by
    rw [hSmul,lpNorm_smul hp,abs_of_pos hR]
    change r*lpNorm 4 (x+y+z) < (12389/20000:ℝ) at ht
    change 3*r*lpNorm 4 (x+y+z) ≤ (37167/20000:ℝ)
    linarith only [ht]
  have h3lin : lpNorm 4 (R • x+R • y+R • z)-frameK*
      (lpNorm 4 (R • y+R • z)+lpNorm 4 (R • x+R • z)+lpNorm 4 (R • x+R • y)) ≤ 3-6*frameK := by
    unfold hlawkaDeficit at h3f
    rw [h3S] at h3f
    linarith only [h3f]
  have hframe : RawFrame 4 frameK frameA X := by
    constructor
    · simpa [X,Fin.sum_univ_three] using h3S
    · intro j
      fin_cases j
      · simpa [X,total_eq] using h3x
      · simpa [X,total_eq] using h3y
      · simpa [X,total_eq] using h3z
    · have h : 1 ≤ lpNorm 4 (R • x + R • y + R • z) := by linarith only [h3x,h3y,h3z,h3S]
      simpa [X,total_eq] using h
    · simpa [X,total_eq] using h3t
    · simpa [X,total_eq,pair0,pair1,pair2,Fin.sum_univ_three] using h3lin
  obtain ⟨c,s,hB⟩ := rawFrame_four_oriented X hframe
  exact ⟨R,hR,c,s,hB⟩

private theorem lp_mono_coordinatewise (p : ℝ) (hp : 0 ≤ p)
    (x y : Fin 3 → ℝ) (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : lpNorm p x ≤ lpNorm p y := by
  unfold lpNorm
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp)) (by positivity)

private theorem enlargedBox_dominant_total {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (Y : Matrix3) (hB : enlargedBox Y) (j : Fin 3) : lpNorm p (Y j) < lpNorm p (total Y) := by
  have hR (i : Fin 3) : ‖Y j i‖ ≤ (83/100:ℝ) := by
    have h := hB j i
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    split_ifs at h <;> norm_num [u,ell,v,w] at h ⊢ <;> constructor <;> linarith only [h.1,h.2]
  have hT (i : Fin 3) : (24/25:ℝ) ≤ (total Y) i := by
    rw [total_eq]
    have h0 := hB 0 i; have h1 := hB 1 i; have h2 := hB 2 i
    fin_cases i <;> norm_num [Fin.ext_iff,enlargedBox,u,ell,v,w] at h0 h1 h2 ⊢ <;>
      linarith only [h0.1,h1.1,h2.1]
  have hR4 := lpNorm_le_card_root_mul (p := 4) (by norm_num) (by norm_num : 0 ≤ (83/100:ℝ)) (Y j) hR
  norm_num at hR4
  have hrow : lpNorm p (Y j) < (6/5:ℝ) := by
    have hh := (near_four_lp hp hp4 (Y j)).2.trans
      (mul_le_mul_of_nonneg_left hR4 (show 0 ≤ 1+normError by norm_num))
    have hroot : (3:ℝ)^(1/4:ℝ) ≤ (33/25:ℝ) := rpow_three_upper.trans (by norm_num)
    norm_num [normError] at hh
    linarith only [hh,hroot]
  have hT4 := lp_mono_coordinatewise 4 (by norm_num) (fun _ => 24/25) (total Y) (fun i => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (24/25:ℝ) by norm_num)]
    exact (hT i).trans (le_abs_self _))
  rw [lpNorm_const (by norm_num : (0:ℝ)<4)] at hT4
  norm_num at hT4
  have hroot : (131/100:ℝ) ≤ (3:ℝ)^(1/4:ℝ) := by
    have h := le_rpow_of_pow_le (x := (3:ℝ)) (X := 131/100) (by norm_num) 1 4 (by norm_num) (by norm_num)
    simpa using h
  have htotal := (near_four_lp hp hp4 (total Y)).1
  linarith only [hrow,hT4,hroot,htotal]

private theorem scaled_orientation_dominance {p r : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (hr : 0 < r) (c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x y z : Fin 3 → ℝ)
    (hB : enlargedBox (transform (Equiv.refl (Fin 3)) c s ![r • x,r • y,r • z])) :
    lpNorm p x < lpNorm p (x+y+z) ∧ lpNorm p y < lpNorm p (x+y+z) ∧
      lpNorm p z < lpNorm p (x+y+z) := by
  have hp₀ := (by norm_num : (0:ℝ) < explicitCutoff).trans_le hp
  let X : Matrix3 := ![r • x,r • y,r • z]
  let Y := transform (Equiv.refl (Fin 3)) c s X
  have hY (j : Fin 3) : lpNorm p (Y j) = lpNorm p (X j) := norm_transform p c s (X j)
  have hT : lpNorm p (total Y) = r * lpNorm p (x+y+z) := by
    change lpNorm p (total (transform (Equiv.refl (Fin 3)) c s X)) = _
    rw [total_transform,norm_transform,total_eq]
    change lpNorm p (r • x+r • y+r • z) = _
    rw [← smul_add,← smul_add,lpNorm_smul hp₀,abs_of_pos hr]
  have hD (j : Fin 3) : lpNorm p (X j) < r*lpNorm p (x+y+z) := by
    have h := enlargedBox_dominant_total hp hp4 Y hB j
    rwa [hY,hT] at h
  have h₀ := hD 0
  have h₁ := hD 1
  have h₂ := hD 2
  change lpNorm p (r • x) < _ at h₀
  change lpNorm p (r • y) < _ at h₁
  change lpNorm p (r • z) < _ at h₂
  simp only [lpNorm_smul hp₀, abs_of_pos hr] at h₀ h₁ h₂
  exact ⟨lt_of_mul_lt_mul_left h₀ hr.le,lt_of_mul_lt_mul_left h₁ hr.le,
    lt_of_mul_lt_mul_left h₂ hr.le⟩

private theorem no_larger_four_first {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hxp : lpNorm p x ≤ lpNorm p (x+y+z))
    (hxy : lpNorm 4 y ≤ lpNorm 4 x) (hxz : lpNorm 4 z ≤ lpNorm 4 x) :
    lpNorm 4 x ≤ lpNorm 4 (x+y+z) := by
  by_contra! hx
  let u := -(x+y+z)
  have hs : u+y+z = -x := by dsimp [u]; abel
  have hxy' : u+y = -(x+z) := by dsimp [u]; abel
  have hxz' : u+z = -(x+y) := by dsimp [u]; abel
  have hu (a : ℝ) : lpNorm a u = lpNorm a (x+y+z) := lpNorm_neg a _
  have hh : hlawkaDeficit 4 frameK u y z = hlawkaDeficit 4 frameK x y z +
      (2*frameK-2)*(lpNorm 4 (x+y+z)-lpNorm 4 x) := by
    unfold hlawkaDeficit
    rw [hs,hxy',hxz',hu]
    simp only [lpNorm_neg]
    ring
  have hnew : hlawkaDeficit 4 frameK u y z < 0 := by
    rw [hh]
    exact add_neg_of_neg_of_nonpos hf
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hx.le))
  obtain ⟨r,hr,c,s,hB⟩ := fixed_four_failure_into_box u y z hnew
    (by simpa only [hs,hu,lpNorm_neg] using hx.le)
    (by simpa only [hs,lpNorm_neg] using hxy)
    (by simpa only [hs,lpNorm_neg] using hxz)
  have hpDom := (scaled_orientation_dominance hp hp4 hr c s u y z hB).1
  rw [hs,hu,lpNorm_neg] at hpDom
  exact (not_lt_of_ge hxp) hpDom

private theorem largest_remains_four {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4)
    (x y z : Fin 3 → ℝ) (hf : hlawkaDeficit 4 frameK x y z < 0)
    (hx : lpNorm p x ≤ lpNorm p (x+y+z)) (hy : lpNorm p y ≤ lpNorm p (x+y+z))
    (hz : lpNorm p z ≤ lpNorm p (x+y+z)) :
    lpNorm 4 x ≤ lpNorm 4 (x+y+z) ∧ lpNorm 4 y ≤ lpNorm 4 (x+y+z) ∧
      lpNorm 4 z ≤ lpNorm 4 (x+y+z) := by
  let N := fun i : Fin 3 => lpNorm 4 (![x,y,z] i)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ N Finset.univ_nonempty
  have h0 := hi 0 (Finset.mem_univ _)
  have h1 := hi 1 (Finset.mem_univ _)
  have h2 := hi 2 (Finset.mem_univ _)
  have hmax : N i ≤ lpNorm 4 (x+y+z) := by
    fin_cases i
    · exact no_larger_four_first hp hp4 x y z hf hx h1 h2
    · rw [add_comm x y] at hy ⊢
      exact no_larger_four_first hp hp4 y x z
        (by rwa [Failure.hlawkaDeficit_swap_left]) hy h0 h2
    · have hsum : x+y+z = z+x+y := by abel
      rw [hsum] at hz ⊢
      exact no_larger_four_first hp hp4 z x y
        (by rwa [Failure.hlawkaDeficit_swap_left,Failure.hlawkaDeficit_swap_right]) hz h0 h1
  exact ⟨h0.trans hmax,h1.trans hmax,h2.trans hmax⟩

private theorem real_for_explicit_cutoff {p : ℝ} (hp : explicitCutoff ≤ p) (hp4 : p ≤ 4) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  have hp₁ := (by norm_num : (1:ℝ) < explicitCutoff).trans_le hp
  have hp₀ := zero_lt_one.trans hp₁
  have hmin := (by norm_num : nearMin ≤ explicitCutoff).trans hp
  have hK₁ := one_le_cyclicConstant hp₁
  have hKlo : frameK < cyclicConstant p :=
    (lt_add_of_pos_right frameK (by norm_num : 0 < (1/1000000:ℝ))).trans (near_four_cyclic_lower hp hp4)
  have hKhi := near_four_cyclic_upper hp hp4
  intro x y z
  by_contra h
  have hf : hlawkaDeficit p (cyclicConstant p) x y z < 0 := by
    rw [HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    exact sub_neg.mpr (lt_of_not_ge h)
  obtain ⟨x,y,z,hf,hS,hxp,hyp,hzp⟩ := exists_normalized_failure hp₀ hK₁ x y z hf
  have h4 := failure_transfers_to_four hp hp4 x y z hS hf
  obtain ⟨hx,hy,hz⟩ := largest_remains_four hp hp4 x y z h4 hxp hyp hzp
  obtain ⟨r,hr,c,s,hB⟩ := fixed_four_failure_into_box x y z h4 hx hy hz
  have hD := enlargedBox_nonnegative hmin hKlo hKhi _ hB
  change 0 ≤ hlawkaDeficit p (cyclicConstant p)
    (orient c (fun h => signValue (s h)) (r • x)) (orient c (fun h => signValue (s h)) (r • y))
      (orient c (fun h => signValue (s h)) (r • z)) at hD
  rw [hlawkaDeficit_orient p (cyclicConstant p) c _ _ _ _ (fun h => abs_signValue (s h)),
    Failure.hlawkaDeficit_smul hp₀, abs_of_pos hr] at hD
  exact (not_lt_of_ge hD) (mul_neg_of_pos_of_neg hr hf)

private theorem cutoff_39999999_div_10000000 (p : ℝ) (hp : 39999999/10000000 ≤ p) :
    IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
      (cyclicConstant p) := by
  by_cases h4 : 4 ≤ p
  · exact cutoff4 p h4
  · exact HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p
      ((by norm_num : (1:ℝ) < explicitCutoff).trans_le hp) (real_for_explicit_cutoff hp (le_of_not_ge h4))

end
end HlawkaSchatten.DiagonalCutoff4

private theorem accepted_continuation_replay : ∃ q : ℝ, 2 < q ∧ q < 4 ∧ ∀ p : ℝ, q ≤ p →
    IsLeast {C : ℝ | ∀ n : ℕ, HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C}
      (cyclicConstant p) := by
  refine ⟨39999999/10000000, by norm_num, by norm_num, ?_⟩
  exact HlawkaSchatten.DiagonalCutoff4.cutoff_39999999_div_10000000



namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]

private theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]

private theorem lpNorm_affine_rectangle {p a l u l' u' c b b' : ℝ} (ha : 1 ≤ a) (hap : a ≤ p)
    (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    {x y : ℝ} (hxL : l ≤ x) (hxU : x ≤ u) (hyL : l' ≤ y) (hyU : y ≤ u') :
    lpNorm p ![1,x,y] ≤ c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hconv := convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha
  have interpolate {f g : Fin 3 → ℝ} {r s rBound sBound : ℝ}
      (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s=1)
      (hf : lpNorm a f ≤ rBound) (hg : lpNorm a g ≤ sBound) :
      lpNorm a (r • f+s • g) ≤ r*rBound+s*sBound := by
    have hh := hconv.2 (Set.mem_univ f) (Set.mem_univ g) hr hs hrs
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hf hr) (mul_le_mul_of_nonneg_left hg hs))
  let t := (x-l)/(u-l)
  let s := (y-l')/(u'-l')
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) (sub_pos.mpr hlu).le
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyL) (sub_pos.mpr hlu').le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith only [hxU])
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlu')).mpr (by linarith only [hyU])
  have htt : (1-t)*l+t*u=x := by
    dsimp [t]; field_simp [sub_ne_zero.mpr hlu.ne']; ring
  have hss : (1-s)*l'+s*u'=y := by
    dsimp [s]; field_simp [sub_ne_zero.mpr hlu'.ne']; ring
  have hY (z : ℝ) : (1-s) • ![1,z,l']+s • ![1,z,u'] = ![1,z,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, hss] <;> ring
  have hX : (1-t) • ![1,l,y]+t • ![1,u,y] = ![1,x,y] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, htt] <;> ring
  have hL : lpNorm a ![1,l,y] ≤ c+b*l+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hll hluC
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have hU : lpNorm a ![1,u,y] ≤ c+b*u+b'*y := by
    have h := interpolate (sub_nonneg.mpr hs1) hs0 (by ring : 1-s+s=1) hul huu
    rw [hY] at h
    calc
      _ ≤ _ := h
      _ = _ := by rw [← hss]; ring
  have h := interpolate (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1) hL hU
  rw [hX] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [← htt]; ring

private theorem chart_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1 ≤ a) (hap : a ≤ p) (hlu : l < u) (hlu' : l' < u')
    (hll : lpNorm a ![1,l,l'] ≤ c+b*l+b'*l') (hluC : lpNorm a ![1,l,u'] ≤ c+b*l+b'*u')
    (hul : lpNorm a ![1,u,l'] ≤ c+b*u+b'*l') (huu : lpNorm a ![1,u,u'] ≤ c+b*u+b'*u')
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hm : 0 < signedPair X signs i (orders i 0))
    (hZ : l*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hZZ : signedPair X signs i (orders i 1) ≤ u*signedPair X signs i (orders i 0))
    (hW : l'*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hWW : signedPair X signs i (orders i 2) ≤ u'*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ c*signedPair X signs i (orders i 0)+
      b*signedPair X signs i (orders i 1)+b'*signedPair X signs i (orders i 2) := by
  let M := signedPair X signs i (orders i 0)
  let U := signedPair X signs i (orders i 1)
  let V := signedPair X signs i (orders i 2)
  have hM : 0 < M := hm
  have h : lpNorm p ![1,U/M,V/M] ≤ c+b*(U/M)+b'*(V/M) :=
    lpNorm_affine_rectangle ha hap hlu hlu' hll hluC hul huu
      ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
      ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW)
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i) ≤ c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V] ≤ c*M+b*U+b'*V
  rw [← hs, lpNorm_smul (by linarith only [ha,hap] : 0 < p), abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring

end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem rational_nat_power_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : decide (a^m*d^n ≤ c^n*b^m) = true) :
    ((a:ℝ)/(b:ℝ))^m ≤ ((c:ℝ)/(d:ℝ))^n := by
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_pow,div_pow,(div_le_div_iff₀ (pow_pos hB m) (pow_pos hD n))]
  exact_mod_cast (of_decide_eq_true h)

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
private theorem windowEnvelopeRoot_mono {p b : ℝ} (hp : 0 < p) (hpb : p ≤ b)
    {q : ℝ} (hq : 0 ≤ q) : scalarEnvelopeRoot p q ≤ scalarEnvelopeRoot b q := by
  have hb : 0 < b := hp.trans_le hpb
  have hj := (Real.concaveOn_rpow (p := p/b) (by positivity) ((div_le_one hb).2 hpb)).2
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show q^(b:ℝ) ∈ Set.Ici 0 from Real.rpow_nonneg hq _)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul,mul_one,Real.one_rpow,← Real.rpow_mul hq] at hj
  have he : (b:ℝ)*(p/b)=p := by field_simp
  rw [he] at hj
  have hj' : (1+q^p)/2 ≤ ((1+q^(b:ℝ))/2)^(p/b) := by
    rw [show (1+q^p)/2 = (1/2:ℝ)+1/2*q^p by ring,
      show (1+q^(b:ℝ))/2 = (1/2:ℝ)+1/2*q^(b:ℝ) by ring]
    exact hj
  unfold scalarEnvelopeRoot
  have hh := Real.rpow_le_rpow (show 0 ≤ (1+q^p)/2 by positivity) hj' (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (show 0 ≤ (1+q^(b:ℝ))/2 by positivity)] at hh
  have ht : (p/b)*(1/p)=1/b := by field_simp
  rwa [ht] at hh

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem window_scalar_bounds (p : ℝ) (ha : (399/100 : ℝ) ≤ p) (hb : p ≤ (4 : ℝ)) :
    (146311/100000 : ℝ) < cyclicConstant p ∧ scalarEnvelope p (621457/1000000 : ℝ) < (146311/100000 : ℝ) ∧
      (47457/62500 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by
  have hpa : 1 < p := by linarith only [ha]
  have hpos : 0 < p := by linarith only [ha]
  have hcu : (3:ℝ)^(100/399 : ℝ) ≤ (13169802490599/10000000000000 : ℝ) := by
    exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (3 : ℝ)) (X := (13169802490599/10000000000000 : ℝ)) (by norm_num) (by norm_num) 100 399 (by norm_num) (by convert rational_nat_power_le 3 1 13169802490599 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hcmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (one_div_le_one_div_of_le (by norm_num : 0 < (399/100 : ℝ)) ha)
  rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num] at hcmono
  have hc : (3:ℝ)^(1/p) ≤ (13169802490599/10000000000000 : ℝ) := hcmono.trans hcu
  have hna : lpNorm (399/100 : ℝ) ![(7493/10000 : ℝ),1,1] ≤ (12342969217471/10000000000000 : ℝ) := by
    have h0 : (7493/10000 : ℝ)^(399/100 : ℝ) ≤ (3161377609469/10000000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (7493/10000 : ℝ)) (X := (3161377609469/10000000000000 : ℝ)) (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 7493 10000 3161377609469 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num))
    have h1 : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (1 : ℝ)) (X := (10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num))
    have h2 : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (1 : ℝ)) (X := (10000000000001/10000000000000 : ℝ)) (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num))
    have hroot : (23161377609471/10000000000000 : ℝ)^(100/399 : ℝ) ≤ (12342969217471/10000000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (23161377609471/10000000000000 : ℝ)) (X := (12342969217471/10000000000000 : ℝ)) (by norm_num) (by norm_num) 100 399 (by norm_num) (by convert rational_nat_power_le 23161377609471 10000000000000 12342969217471 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num))
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(399/100 : ℝ) = (100/399 : ℝ) by norm_num]
    apply le_trans _ hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (7493/10000 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))]
    linarith only [h0,h1,h2]
  have hnb : (10001234204021/5000000000000 : ℝ) ≤ lpNorm (4 : ℝ) ![2,(2507/10000 : ℝ),(2507/10000 : ℝ)] := by
    have h0 : (2 : ℝ)^(4 : ℝ) ≥ (16 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using le_rpow_of_pow_le (x := (2 : ℝ)) (X := (16 : ℝ)) (by norm_num) 4 1 (by norm_num) (by convert rational_nat_power_le 16 1 2 1 1 4 (by decide) (by decide) rfl using 1 <;> norm_num))
    have h1 : (2507/10000 : ℝ)^(4 : ℝ) ≥ (9875460233/2500000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using le_rpow_of_pow_le (x := (2507/10000 : ℝ)) (X := (9875460233/2500000000000 : ℝ)) (by norm_num) 4 1 (by norm_num) (by convert rational_nat_power_le 9875460233 2500000000000 2507 10000 1 4 (by decide) (by decide) rfl using 1 <;> norm_num))
    have h2 : (2507/10000 : ℝ)^(4 : ℝ) ≥ (9875460233/2500000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using le_rpow_of_pow_le (x := (2507/10000 : ℝ)) (X := (9875460233/2500000000000 : ℝ)) (by norm_num) 4 1 (by norm_num) (by convert rational_nat_power_le 9875460233 2500000000000 2507 10000 1 4 (by decide) (by decide) rfl using 1 <;> norm_num))
    have hroot : (20009875460233/1250000000000 : ℝ)^(1/4 : ℝ) ≥ (10001234204021/5000000000000 : ℝ) := by exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using le_rpow_of_pow_le (x := (20009875460233/1250000000000 : ℝ)) (X := (10001234204021/5000000000000 : ℝ)) (by norm_num) 1 4 (by norm_num) (by convert rational_nat_power_le 10001234204021 5000000000000 20009875460233 1250000000000 4 1 (by decide) (by decide) rfl using 1 <;> norm_num))
    unfold lpNorm
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs]
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans hroot
    apply Real.rpow_le_rpow <;> try positivity
    simp only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg (by norm_num : 0 ≤ (2507/10000 : ℝ))]
    linarith only [h0,h1,h2]
  have hA : cyclicA p (7493/10000 : ℝ) ≤ (12342969217471/10000000000000 : ℝ) := by
    rw [cyclicA_eq_norm (p := p) (t := (7493/10000 : ℝ)) (by norm_num)]
    exact (lpNorm_antitone_exponent_three (by norm_num) ha _).trans hna
  have hB : (10001234204021/5000000000000 : ℝ) ≤ cyclicB p (7493/10000 : ℝ) := by
    rw [cyclicB_eq_norm]
    apply le_trans hnb
    have harg : ![(2:ℝ),(2507/10000 : ℝ),(2507/10000 : ℝ)] = ![2,1-(7493/10000 : ℝ),1-(7493/10000 : ℝ)] := by
      ext j; fin_cases j <;> norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons]
    rw [← harg]
    exact lpNorm_antitone_exponent_three hpa.le hb _
  have hK := cyclicConstant_lower_from_bounds hpa
    (show (7493/10000 : ℝ) ∈ Set.Icc (1/2:ℝ) 2 by norm_num) (by norm_num : (1/2:ℝ) ≤ (146311/100000 : ℝ))
    hA hc hB (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (47457/62500 : ℝ))
  have hqpower : (621457/1000000 : ℝ)^(4 : ℝ) ≤ (1491572393981/10000000000000 : ℝ) := by
    exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (621457/1000000 : ℝ)) (X := (1491572393981/10000000000000 : ℝ)) (by norm_num) (by norm_num) 4 1 (by norm_num) (by convert rational_nat_power_le 621457 1000000 1491572393981 10000000000000 4 1 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hqroot : (11491572393981/20000000000000 : ℝ)^(1/4 : ℝ) ≤ (2176593731527/2500000000000 : ℝ) := by
    exact (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using rpow_le_of_pow_le (x := (11491572393981/20000000000000 : ℝ)) (X := (2176593731527/2500000000000 : ℝ)) (by norm_num) (by norm_num) 1 4 (by norm_num) (by convert rational_nat_power_le 11491572393981 20000000000000 2176593731527 2500000000000 1 4 (by decide) (by decide) rfl using 1 <;> norm_num))
  have hq : scalarEnvelopeRoot (4 : ℝ) (621457/1000000 : ℝ) ≤ (2176593731527/2500000000000 : ℝ) := by
    unfold scalarEnvelopeRoot
    rw [show (1:ℝ)/(4 : ℝ) = (1/4 : ℝ) by norm_num]
    apply le_trans _ hqroot
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    linarith only [hqpower]
  have hpq := (windowEnvelopeRoot_mono hpos hb (by norm_num : 0 ≤ (621457/1000000 : ℝ))).trans hq
  have hdenom : 0 < 2*(1-scalarEnvelopeRoot p (621457/1000000 : ℝ)) := by linarith only [hpq]
  refine ⟨hK, ?_, ?_⟩
  · unfold scalarEnvelope
    exact (div_lt_iff₀ hdenom).mpr (by linarith only [hpq])
  · linarith only [hd]

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private theorem signed_main_le_norm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem full_chart_cap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (948618515433/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (636282729867/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (5948618515433/5000000000000 : ℝ) ^ (399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by norm_num)
  have h2 : (3:ℝ) ≤ (65849012453/50000000000 : ℝ) ^ (399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by norm_num)
  exact chart_majorant hp (by norm_num : 0 < (399/100 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private theorem chart_vertex_0 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(0 : ℝ)] ≤ (5000000015433/5000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000000000001/5000000000000 : ℝ) ≤ (5000000015433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000000000001 5000000000000 5000000015433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_1 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/2 : ℝ)] ≤ (5077071290433/5000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (5077071290433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 5077071290433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_2 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (5948618515433/5000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (5948618515433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 5948618515433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_3 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (6025689790433/5000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (6025689790433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 6025689790433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_0 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (5000000015433/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1897237/10000000 : ℝ)*signedPair X signs i (orders i 1)+(3082851/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (5000000015433/5000000000000 : ℝ)) (b := (1897237/10000000 : ℝ)) (b' := (3082851/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1 : ℝ))
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_0 using 1 <;> norm_num
  · convert chart_vertex_1 using 1 <;> norm_num
  · convert chart_vertex_2 using 1 <;> norm_num
  · convert chart_vertex_3 using 1 <;> norm_num

private theorem chart_vertex_4 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1 : ℝ)] ≤ (5948618515433/5000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (5948618515433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 5948618515433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_5 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (5994989440433/5000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (5994989440433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 5994989440433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_6 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1 : ℝ)] ≤ (6866536665433/5000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (15000000000001/5000000000000 : ℝ) ≤ (6866536665433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 15000000000001 5000000000000 6866536665433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_1 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (4205524065433/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(18358363/100000000 : ℝ)*signedPair X signs i (orders i 1)+(34861889/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (4205524065433/5000000000000 : ℝ)) (b := (18358363/100000000 : ℝ)) (b' := (34861889/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1 : ℝ))
    (by norm_num : (1/2 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_1 using 1 <;> norm_num
  · convert chart_vertex_4 using 1 <;> norm_num
  · convert chart_vertex_5 using 1 <;> norm_num
  · convert chart_vertex_6 using 1 <;> norm_num

private theorem chart_vertex_7 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (5077071290433/5000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (5077071290433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 5077071290433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_8 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1 : ℝ)] ≤ (6025689790433/5000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (6025689790433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 6025689790433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_2 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (5000000015433/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(3082851/100000000 : ℝ)*signedPair X signs i (orders i 1)+(1897237/10000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (5000000015433/5000000000000 : ℝ)) (b := (3082851/100000000 : ℝ)) (b' := (1897237/10000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/2 : ℝ))
    (by norm_num : (0 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_0 using 1 <;> norm_num
  · convert chart_vertex_4 using 1 <;> norm_num
  · convert chart_vertex_7 using 1 <;> norm_num
  · convert chart_vertex_8 using 1 <;> norm_num

private theorem chart_vertex_9 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1 : ℝ)] ≤ (6897237015433/5000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (15000000000001/5000000000000 : ℝ) ≤ (6897237015433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 15000000000001 5000000000000 6897237015433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_3 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (5000000015433/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1897237/10000000 : ℝ)*signedPair X signs i (orders i 1)+(1897237/10000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (5000000015433/5000000000000 : ℝ)) (b := (1897237/10000000 : ℝ)) (b' := (1897237/10000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1 : ℝ))
    (by norm_num : (0 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_0 using 1 <;> norm_num
  · convert chart_vertex_4 using 1 <;> norm_num
  · convert chart_vertex_2 using 1 <;> norm_num
  · convert chart_vertex_9 using 1 <;> norm_num

private theorem chart_vertex_10 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1 : ℝ)] ≤ (5994989440433/5000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (5994989440433/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 5994989440433 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_4 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (4205524065433/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(34861889/100000000 : ℝ)*signedPair X signs i (orders i 1)+(18358363/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (4205524065433/5000000000000 : ℝ)) (b := (34861889/100000000 : ℝ)) (b' := (18358363/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/2 : ℝ) < (1 : ℝ))
    (by norm_num : (0 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_7 using 1 <;> norm_num
  · convert chart_vertex_10 using 1 <;> norm_num
  · convert chart_vertex_2 using 1 <;> norm_num
  · convert chart_vertex_6 using 1 <;> norm_num

private theorem chart_vertex_11 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(0 : ℝ)] ≤ (10000000000001/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000000000001/5000000000000 : ℝ) ≤ (10000000000001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000000000001 5000000000000 10000000000001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_12 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/4 : ℝ)] ≤ (10009912075001/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (10009912075001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 10009912075001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_13 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(0 : ℝ)] ≤ (10009912075001/10000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (10009912075001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 10009912075001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_14 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(1/4 : ℝ)] ≤ (10019824150001/10000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (251980389609/250000000000 : ℝ) ≤ (10019824150001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 251980389609 250000000000 10019824150001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_5 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(396483/100000000 : ℝ)*signedPair X signs i (orders i 1)+(396483/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000000001/10000000000000 : ℝ)) (b := (396483/100000000 : ℝ)) (b' := (396483/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/4 : ℝ))
    (by norm_num : (0 : ℝ) < (1/4 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_11 using 1 <;> norm_num
  · convert chart_vertex_12 using 1 <;> norm_num
  · convert chart_vertex_13 using 1 <;> norm_num
  · convert chart_vertex_14 using 1 <;> norm_num

private theorem chart_vertex_15 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(0 : ℝ)] ≤ (500000000741/500000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000000000001/5000000000000 : ℝ) ≤ (500000000741/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000000000001 5000000000000 500000000741 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_16 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/4 : ℝ)] ≤ (500495604491/500000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (500495604491/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 500495604491 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_17 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (507707128241/500000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (507707128241/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 507707128241 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_18 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/4 : ℝ)] ≤ (508202731991/500000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (508202731991/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 508202731991 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_6 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (500000000741/500000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(3082851/100000000 : ℝ)*signedPair X signs i (orders i 1)+(396483/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (500000000741/500000000000 : ℝ)) (b := (3082851/100000000 : ℝ)) (b' := (396483/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/2 : ℝ))
    (by norm_num : (0 : ℝ) < (1/4 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_15 using 1 <;> norm_num
  · convert chart_vertex_16 using 1 <;> norm_num
  · convert chart_vertex_17 using 1 <;> norm_num
  · convert chart_vertex_18 using 1 <;> norm_num

private theorem chart_vertex_19 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(0 : ℝ)] ≤ (5004956036663/5000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (5004956036663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 5004956036663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_20 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(1/4 : ℝ)] ≤ (5009897436663/5000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (251980389609/250000000000 : ℝ) ≤ (5009897436663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 251980389609 250000000000 5009897436663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_21 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (5077071286663/5000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (5077071286663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 5077071286663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_22 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/4 : ℝ)] ≤ (5082012686663/5000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (5082012686663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 5082012686663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_7 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/4 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (4932840786663/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(288461/5000000 : ℝ)*signedPair X signs i (orders i 1)+(24707/6250000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (4932840786663/5000000000000 : ℝ)) (b := (288461/5000000 : ℝ)) (b' := (24707/6250000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/4 : ℝ) < (1/2 : ℝ))
    (by norm_num : (0 : ℝ) < (1/4 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_19 using 1 <;> norm_num
  · convert chart_vertex_20 using 1 <;> norm_num
  · convert chart_vertex_21 using 1 <;> norm_num
  · convert chart_vertex_22 using 1 <;> norm_num

private theorem chart_vertex_23 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/4 : ℝ)] ≤ (5004956036663/5000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (5004956036663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 5004956036663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_24 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/2 : ℝ)] ≤ (5077071286663/5000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (5077071286663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 5077071286663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_25 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(1/2 : ℝ)] ≤ (5082012686663/5000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (5082012686663/5000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 5082012686663 5000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_8 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/4 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (4932840786663/5000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(24707/6250000 : ℝ)*signedPair X signs i (orders i 1)+(288461/5000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (4932840786663/5000000000000 : ℝ)) (b := (24707/6250000 : ℝ)) (b' := (288461/5000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/4 : ℝ))
    (by norm_num : (1/4 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_23 using 1 <;> norm_num
  · convert chart_vertex_24 using 1 <;> norm_num
  · convert chart_vertex_20 using 1 <;> norm_num
  · convert chart_vertex_25 using 1 <;> norm_num

private theorem chart_vertex_26 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/2 : ℝ)] ≤ (507707128241/500000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (507707128241/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 507707128241 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_27 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(0 : ℝ)] ≤ (500495604491/500000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (500495604491/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 500495604491 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_28 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(1/2 : ℝ)] ≤ (508202731991/500000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (508202731991/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 508202731991 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_9 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/4 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (500000000741/500000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(396483/100000000 : ℝ)*signedPair X signs i (orders i 1)+(3082851/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (500000000741/500000000000 : ℝ)) (b := (396483/100000000 : ℝ)) (b' := (3082851/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/4 : ℝ))
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_15 using 1 <;> norm_num
  · convert chart_vertex_26 using 1 <;> norm_num
  · convert chart_vertex_27 using 1 <;> norm_num
  · convert chart_vertex_28 using 1 <;> norm_num

private theorem chart_vertex_29 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/4 : ℝ)] ≤ (10009912074097/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (10009912074097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 10009912074097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_30 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/2 : ℝ)] ≤ (10154142574097/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (10154142574097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 10154142574097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_31 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/4 : ℝ)] ≤ (10163612324097/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (10163612324097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 10163612324097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_32 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (10307842824097/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (2814673609393/2500000000000 : ℝ) ≤ (10307842824097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2814673609393 2500000000000 10307842824097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_10 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/4 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9865681574097/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(614801/20000000 : ℝ)*signedPair X signs i (orders i 1)+(288461/5000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9865681574097/10000000000000 : ℝ)) (b := (614801/20000000 : ℝ)) (b' := (288461/5000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/2 : ℝ))
    (by norm_num : (1/4 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_29 using 1 <;> norm_num
  · convert chart_vertex_30 using 1 <;> norm_num
  · convert chart_vertex_31 using 1 <;> norm_num
  · convert chart_vertex_32 using 1 <;> norm_num

private theorem chart_vertex_33 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (515414255741/500000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (2814673609393/2500000000000 : ℝ) ≤ (515414255741/500000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2814673609393 2500000000000 515414255741 500000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_11 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (500000000741/500000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(3082851/100000000 : ℝ)*signedPair X signs i (orders i 1)+(3082851/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (500000000741/500000000000 : ℝ)) (b := (3082851/100000000 : ℝ)) (b' := (3082851/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/2 : ℝ))
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_15 using 1 <;> norm_num
  · convert chart_vertex_26 using 1 <;> norm_num
  · convert chart_vertex_17 using 1 <;> norm_num
  · convert chart_vertex_33 using 1 <;> norm_num

private theorem chart_vertex_34 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(0 : ℝ)] ≤ (10009912074097/10000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10039607792181/10000000000000 : ℝ) ≤ (10009912074097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10039607792181 10000000000000 10009912074097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_35 : lpNorm (399/100 : ℝ) ![1,(1/4 : ℝ),(1/2 : ℝ)] ≤ (10163612324097/10000000000000 : ℝ) := by
  have hb : (1/4 : ℝ)^(399/100 : ℝ) ≤ (1980389609/500000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 4 1980389609 500000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5334477505483/5000000000000 : ℝ) ≤ (10163612324097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5334477505483 5000000000000 10163612324097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_36 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (10154142574097/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (10154142574097/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 10154142574097 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_12 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/4 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9865681574097/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(288461/5000000 : ℝ)*signedPair X signs i (orders i 1)+(614801/20000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9865681574097/10000000000000 : ℝ)) (b := (288461/5000000 : ℝ)) (b' := (614801/20000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/4 : ℝ) < (1/2 : ℝ))
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_34 using 1 <;> norm_num
  · convert chart_vertex_35 using 1 <;> norm_num
  · convert chart_vertex_36 using 1 <;> norm_num
  · convert chart_vertex_32 using 1 <;> norm_num

private theorem chart_vertex_37 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(0 : ℝ)] ≤ (10154142582327/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (10154142582327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 10154142582327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_38 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1/2 : ℝ)] ≤ (10301590182327/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (2814673609393/2500000000000 : ℝ) ≤ (10301590182327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2814673609393 2500000000000 10301590182327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_39 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(0 : ℝ)] ≤ (11897237032327/10000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (11897237032327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 11897237032327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_40 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (12044684632327/10000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (12044684632327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 12044684632327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_13 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (8411048132327/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(34861889/100000000 : ℝ)*signedPair X signs i (orders i 1)+(368619/12500000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (8411048132327/10000000000000 : ℝ)) (b := (34861889/100000000 : ℝ)) (b' := (368619/12500000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/2 : ℝ) < (1 : ℝ))
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_37 using 1 <;> norm_num
  · convert chart_vertex_38 using 1 <;> norm_num
  · convert chart_vertex_39 using 1 <;> norm_num
  · convert chart_vertex_40 using 1 <;> norm_num

private theorem chart_vertex_41 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/2 : ℝ)] ≤ (10154142582327/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10629347218787/10000000000000 : ℝ) ≤ (10154142582327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10629347218787 10000000000000 10154142582327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_42 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1 : ℝ)] ≤ (11897237032327/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (10000000000001/5000000000000 : ℝ) ≤ (11897237032327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 10000000000001 5000000000000 11897237032327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_43 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1 : ℝ)] ≤ (12044684632327/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (12044684632327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 12044684632327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_14 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/2 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (8411048132327/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(368619/12500000 : ℝ)*signedPair X signs i (orders i 1)+(34861889/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (8411048132327/10000000000000 : ℝ)) (b := (368619/12500000 : ℝ)) (b' := (34861889/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_41 using 1 <;> norm_num
  · convert chart_vertex_42 using 1 <;> norm_num
  · convert chart_vertex_38 using 1 <;> norm_num
  · convert chart_vertex_43 using 1 <;> norm_num

private theorem chart_vertex_44 : lpNorm (399/100 : ℝ) ![1,(1/2 : ℝ),(1 : ℝ)] ≤ (11989978882327/10000000000000 : ℝ) := by
  have hb : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (11989978882327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 11989978882327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_45 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1/2 : ℝ)] ≤ (11989978882327/10000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/2 : ℝ)^(399/100 : ℝ) ≤ (314673609393/5000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 2 314673609393 5000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (20629347218787/10000000000000 : ℝ) ≤ (11989978882327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 20629347218787 10000000000000 11989978882327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_46 : lpNorm (399/100 : ℝ) ![1,(1 : ℝ),(1 : ℝ)] ≤ (13678367582327/10000000000000 : ℝ) := by
  have hb : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1 : ℝ)^(399/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 1 10000000000001 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (15000000000001/5000000000000 : ℝ) ≤ (13678367582327/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 15000000000001 5000000000000 13678367582327 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_15 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/2 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (6924812782327/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(16883887/50000000 : ℝ)*signedPair X signs i (orders i 1)+(16883887/50000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (6924812782327/10000000000000 : ℝ)) (b := (16883887/50000000 : ℝ)) (b' := (16883887/50000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/2 : ℝ) < (1 : ℝ))
    (by norm_num : (1/2 : ℝ) < (1 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_38 using 1 <;> norm_num
  · convert chart_vertex_44 using 1 <;> norm_num
  · convert chart_vertex_45 using 1 <;> norm_num
  · convert chart_vertex_46 using 1 <;> norm_num

private theorem chart_vertex_47 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(0 : ℝ)] ≤ (10000000005787/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000000000001/5000000000000 : ℝ) ≤ (10000000005787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000000000001 5000000000000 10000000005787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_48 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/5 : ℝ)] ≤ (10004072605787/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008129796731/5000000000000 : ℝ) ≤ (10004072605787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008129796731 5000000000000 10004072605787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_49 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(0 : ℝ)] ≤ (10004072605787/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008129796731/5000000000000 : ℝ) ≤ (10004072605787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008129796731 5000000000000 10004072605787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_50 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/5 : ℝ)] ≤ (10008145205787/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5016259593461/5000000000000 : ℝ) ≤ (10008145205787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5016259593461 5000000000000 10008145205787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_16 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000005787/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(20363/10000000 : ℝ)*signedPair X signs i (orders i 1)+(20363/10000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000005787/10000000000000 : ℝ)) (b := (20363/10000000 : ℝ)) (b' := (20363/10000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/5 : ℝ))
    (by norm_num : (0 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_47 using 1 <;> norm_num
  · convert chart_vertex_48 using 1 <;> norm_num
  · convert chart_vertex_49 using 1 <;> norm_num
  · convert chart_vertex_50 using 1 <;> norm_num

private theorem chart_vertex_51 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(2/5 : ℝ)] ≤ (10064133485787/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133485787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133485787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_52 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(2/5 : ℝ)] ≤ (10068206085787/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068206085787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068206085787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_17 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000005787/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(20363/10000000 : ℝ)*signedPair X signs i (orders i 1)+(1603337/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000005787/10000000000000 : ℝ)) (b := (20363/10000000 : ℝ)) (b' := (1603337/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/5 : ℝ))
    (by norm_num : (0 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_47 using 1 <;> norm_num
  · convert chart_vertex_51 using 1 <;> norm_num
  · convert chart_vertex_49 using 1 <;> norm_num
  · convert chart_vertex_52 using 1 <;> norm_num

private theorem chart_vertex_53 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(0 : ℝ)] ≤ (10004072609647/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008129796731/5000000000000 : ℝ) ≤ (10004072609647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008129796731 5000000000000 10004072609647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_54 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/5 : ℝ)] ≤ (10008140269647/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5016259593461/5000000000000 : ℝ) ≤ (10008140269647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5016259593461 5000000000000 10008140269647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_55 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(0 : ℝ)] ≤ (10064133469647/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133469647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133469647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_56 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(1/5 : ℝ)] ≤ (10068201129647/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068201129647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068201129647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_18 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9944011749647/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(3003043/100000000 : ℝ)*signedPair X signs i (orders i 1)+(203383/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9944011749647/10000000000000 : ℝ)) (b := (3003043/100000000 : ℝ)) (b' := (203383/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/5 : ℝ) < (2/5 : ℝ))
    (by norm_num : (0 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_53 using 1 <;> norm_num
  · convert chart_vertex_54 using 1 <;> norm_num
  · convert chart_vertex_55 using 1 <;> norm_num
  · convert chart_vertex_56 using 1 <;> norm_num

private theorem chart_vertex_57 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(1/5 : ℝ)] ≤ (10004072609647/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008129796731/5000000000000 : ℝ) ≤ (10004072609647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008129796731 5000000000000 10004072609647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_58 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(2/5 : ℝ)] ≤ (10064133469647/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133469647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133469647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_59 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(2/5 : ℝ)] ≤ (10068201129647/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068201129647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068201129647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_19 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9944011749647/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(203383/100000000 : ℝ)*signedPair X signs i (orders i 1)+(3003043/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9944011749647/10000000000000 : ℝ)) (b := (203383/100000000 : ℝ)) (b' := (3003043/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/5 : ℝ))
    (by norm_num : (1/5 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_57 using 1 <;> norm_num
  · convert chart_vertex_58 using 1 <;> norm_num
  · convert chart_vertex_54 using 1 <;> norm_num
  · convert chart_vertex_59 using 1 <;> norm_num

private theorem chart_vertex_60 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(0 : ℝ)] ≤ (10064133485787/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133485787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133485787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_61 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(1/5 : ℝ)] ≤ (10068206085787/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068206085787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068206085787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_20 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000005787/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1603337/100000000 : ℝ)*signedPair X signs i (orders i 1)+(20363/10000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000005787/10000000000000 : ℝ)) (b := (1603337/100000000 : ℝ)) (b' := (20363/10000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (2/5 : ℝ))
    (by norm_num : (0 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_47 using 1 <;> norm_num
  · convert chart_vertex_48 using 1 <;> norm_num
  · convert chart_vertex_60 using 1 <;> norm_num
  · convert chart_vertex_61 using 1 <;> norm_num

private theorem chart_vertex_62 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(2/5 : ℝ)] ≤ (10068129049647/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068129049647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068129049647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_63 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(2/5 : ℝ)] ≤ (10128189909647/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5258356483909/5000000000000 : ℝ) ≤ (10128189909647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5258356483909 5000000000000 10128189909647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_21 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9944011749647/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(3003043/100000000 : ℝ)*signedPair X signs i (orders i 1)+(1601411/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9944011749647/10000000000000 : ℝ)) (b := (3003043/100000000 : ℝ)) (b' := (1601411/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/5 : ℝ) < (2/5 : ℝ))
    (by norm_num : (0 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_53 using 1 <;> norm_num
  · convert chart_vertex_62 using 1 <;> norm_num
  · convert chart_vertex_55 using 1 <;> norm_num
  · convert chart_vertex_63 using 1 <;> norm_num

private theorem chart_vertex_64 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(1/5 : ℝ)] ≤ (10068129049647/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068129049647/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068129049647 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_22 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9944011749647/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1601411/100000000 : ℝ)*signedPair X signs i (orders i 1)+(3003043/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9944011749647/10000000000000 : ℝ)) (b := (1601411/100000000 : ℝ)) (b' := (3003043/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (2/5 : ℝ))
    (by norm_num : (1/5 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_57 using 1 <;> norm_num
  · convert chart_vertex_58 using 1 <;> norm_num
  · convert chart_vertex_64 using 1 <;> norm_num
  · convert chart_vertex_63 using 1 <;> norm_num

private theorem chart_vertex_65 : lpNorm (399/100 : ℝ) ![1,(0 : ℝ),(2/5 : ℝ)] ≤ (10064133480001/10000000000000 : ℝ) := by
  have hb : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133480001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133480001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_66 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(0 : ℝ)] ≤ (10064133480001/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1025835648391/1000000000000 : ℝ) ≤ (10064133480001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1025835648391 1000000000000 10064133480001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_67 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(2/5 : ℝ)] ≤ (10128266960001/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5258356483909/5000000000000 : ℝ) ≤ (10128266960001/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5258356483909 5000000000000 10128266960001 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_23 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000000001/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1603337/100000000 : ℝ)*signedPair X signs i (orders i 1)+(1603337/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000000001/10000000000000 : ℝ)) (b := (1603337/100000000 : ℝ)) (b' := (1603337/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (2/5 : ℝ))
    (by norm_num : (0 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_11 using 1 <;> norm_num
  · convert chart_vertex_65 using 1 <;> norm_num
  · convert chart_vertex_66 using 1 <;> norm_num
  · convert chart_vertex_67 using 1 <;> norm_num

private theorem chart_vertex_68 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(0 : ℝ)] ≤ (10000256455787/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000511646497/5000000000000 : ℝ) ≤ (10000256455787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000511646497 5000000000000 10000256455787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_69 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(1/5 : ℝ)] ≤ (10004329055787/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008641443227/5000000000000 : ℝ) ≤ (10004329055787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008641443227 5000000000000 10004329055787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_24 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/10 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (10000000005787/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(5129/20000000 : ℝ)*signedPair X signs i (orders i 1)+(20363/10000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (10000000005787/10000000000000 : ℝ)) (b := (5129/20000000 : ℝ)) (b' := (20363/10000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (0 : ℝ) < (1/10 : ℝ))
    (by norm_num : (0 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_47 using 1 <;> norm_num
  · convert chart_vertex_48 using 1 <;> norm_num
  · convert chart_vertex_68 using 1 <;> norm_num
  · convert chart_vertex_69 using 1 <;> norm_num

private theorem chart_vertex_70 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(1/5 : ℝ)] ≤ (10004328755787/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008641443227/5000000000000 : ℝ) ≤ (10004328755787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008641443227 5000000000000 10004328755787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_71 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/5 : ℝ)] ≤ (10008144905787/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5016259593461/5000000000000 : ℝ) ≤ (10008144905787/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5016259593461 5000000000000 10008144905787 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_25 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/10 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9996440305787/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(76323/20000000 : ℝ)*signedPair X signs i (orders i 1)+(40723/20000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9996440305787/10000000000000 : ℝ)) (b := (76323/20000000 : ℝ)) (b' := (40723/20000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/10 : ℝ) < (1/5 : ℝ))
    (by norm_num : (0 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_68 using 1 <;> norm_num
  · convert chart_vertex_70 using 1 <;> norm_num
  · convert chart_vertex_49 using 1 <;> norm_num
  · convert chart_vertex_71 using 1 <;> norm_num

private theorem chart_vertex_72 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(0 : ℝ)] ≤ (10000256459491/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5000511646497/5000000000000 : ℝ) ≤ (10000256459491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5000511646497 5000000000000 10000256459491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_73 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(1/10 : ℝ)] ≤ (10000512889491/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5001023292993/5000000000000 : ℝ) ≤ (10000512889491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5001023292993 5000000000000 10000512889491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_74 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(0 : ℝ)] ≤ (10004072609491/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (0 : ℝ)^(399/100 : ℝ) ≤ (1/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 0 1 1 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008129796731/5000000000000 : ℝ) ≤ (10004072609491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008129796731 5000000000000 10004072609491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_75 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/10 : ℝ)] ≤ (10004329039491/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008641443227/5000000000000 : ℝ) ≤ (10004329039491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008641443227 5000000000000 10004329039491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_26 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/10 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (0 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/10 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9996440309491/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(76323/20000000 : ℝ)*signedPair X signs i (orders i 1)+(25643/100000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9996440309491/10000000000000 : ℝ)) (b := (76323/20000000 : ℝ)) (b' := (25643/100000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/10 : ℝ) < (1/5 : ℝ))
    (by norm_num : (0 : ℝ) < (1/10 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_72 using 1 <;> norm_num
  · convert chart_vertex_73 using 1 <;> norm_num
  · convert chart_vertex_74 using 1 <;> norm_num
  · convert chart_vertex_75 using 1 <;> norm_num

private theorem chart_vertex_76 : lpNorm (399/100 : ℝ) ![1,(1/10 : ℝ),(1/5 : ℝ)] ≤ (10004328749491/10000000000000 : ℝ) := by
  have hb : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008641443227/5000000000000 : ℝ) ≤ (10004328749491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008641443227 5000000000000 10004328749491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_77 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/10 : ℝ)] ≤ (10004328749491/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/10 : ℝ)^(399/100 : ℝ) ≤ (1023292993/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 10 1023292993 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5008641443227/5000000000000 : ℝ) ≤ (10004328749491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5008641443227 5000000000000 10004328749491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_78 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/5 : ℝ)] ≤ (10008144609491/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5016259593461/5000000000000 : ℝ) ≤ (10008144609491/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5016259593461 5000000000000 10008144609491 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_27 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/10 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/10 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (1/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9992881169491/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(190793/50000000 : ℝ)*signedPair X signs i (orders i 1)+(190793/50000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9992881169491/10000000000000 : ℝ)) (b := (190793/50000000 : ℝ)) (b' := (190793/50000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/10 : ℝ) < (1/5 : ℝ))
    (by norm_num : (1/10 : ℝ) < (1/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_73 using 1 <;> norm_num
  · convert chart_vertex_76 using 1 <;> norm_num
  · convert chart_vertex_77 using 1 <;> norm_num
  · convert chart_vertex_78 using 1 <;> norm_num

private theorem chart_vertex_79 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(1/5 : ℝ)] ≤ (10008140269399/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5016259593461/5000000000000 : ℝ) ≤ (10008140269399/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5016259593461 5000000000000 10008140269399 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_80 : lpNorm (399/100 : ℝ) ![1,(1/5 : ℝ),(2/5 : ℝ)] ≤ (10068129029399/10000000000000 : ℝ) := by
  have hb : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068129029399/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068129029399 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_81 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(1/5 : ℝ)] ≤ (10068129029399/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (1/5 : ℝ)^(399/100 : ℝ) ≤ (16259593461/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1 5 16259593461 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (1027461607737/1000000000000 : ℝ) ≤ (10068129029399/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 1027461607737 1000000000000 10068129029399 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]

private theorem chart_vertex_82 : lpNorm (399/100 : ℝ) ![1,(2/5 : ℝ),(2/5 : ℝ)] ≤ (10128117789399/10000000000000 : ℝ) := by
  have hb : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hc : (2/5 : ℝ)^(399/100 : ℝ) ≤ (258356483909/10000000000000 : ℝ) := by
    exact rpow_le_of_pow_le (by norm_num) (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 2 5 258356483909 10000000000000 399 100 (by decide) (by decide) rfl using 1 <;> norm_num)
  have hr : (5258356483909/5000000000000 : ℝ) ≤ (10128117789399/10000000000000 : ℝ)^(399/100 : ℝ) := by
    exact le_rpow_of_pow_le (by norm_num) 399 100 (by norm_num) (by convert rational_nat_power_le 5258356483909 5000000000000 10128117789399 10000000000000 100 399 (by decide) (by decide) rfl using 1 <;> norm_num)
  apply norm_cap_power_sum (p := (399/100 : ℝ)) (a := (399/100 : ℝ)) (by norm_num) (by norm_num) (le_refl _) (by norm_num)
  · intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] at hb hc hr ⊢
    linarith only [hb,hc,hr]


private theorem chart_rectangle_28 {p k A d : ℝ} (hpa : (399/100 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3)
    (hM : 0 < signedPair X signs i (orders i 0))
    (hL : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 1))
    (hU : signedPair X signs i (orders i 1) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0))
    (hV : (1/5 : ℝ)*signedPair X signs i (orders i 0) ≤ signedPair X signs i (orders i 2))
    (hW : signedPair X signs i (orders i 2) ≤ (2/5 : ℝ)*signedPair X signs i (orders i 0)) :
    lpNorm p (pair X i) ≤ (9888162749399/10000000000000 : ℝ)*signedPair X signs i (orders i 0)
      +(1499719/50000000 : ℝ)*signedPair X signs i (orders i 1)+(1499719/50000000 : ℝ)*signedPair X signs i (orders i 2) := by
  apply chart_rectangle_cap (c := (9888162749399/10000000000000 : ℝ)) (b := (1499719/50000000 : ℝ)) (b' := (1499719/50000000 : ℝ))
    (by norm_num : 1 ≤ (399/100 : ℝ)) hpa (by norm_num : (1/5 : ℝ) < (2/5 : ℝ))
    (by norm_num : (1/5 : ℝ) < (2/5 : ℝ)) _ _ _ _ X orders signs hx i hM hL hU hV hW
  · convert chart_vertex_79 using 1 <;> norm_num
  · convert chart_vertex_80 using 1 <;> norm_num
  · convert chart_vertex_81 using 1 <;> norm_num
  · convert chart_vertex_82 using 1 <;> norm_num

end HlawkaSchatten.DiagonalCutoff4

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000



private theorem half_weight_budget {q : ℝ} (hq : 1 ≤ q) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (hhalf : w 0=1/2) :
    ScalarBudget q w 1 := by
  let α : Fin 3 → ℝ := ![w 2+w 3,w 1+w 3,w 1+w 2]
  have hs : w 1+w 2+w 3=1/2 := by
    rw [Fin.sum_univ_four,hhalf] at hsum
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact add_nonneg (hw _) (hw _)
  · rw [Fin.sum_univ_three]
    change (w 2+w 3)+(w 1+w 3)+(w 1+w 2) ≤ 1
    linarith only [hs]
  · intro x
    obtain ⟨t,ht⟩ := half_weight_scalar_budget (a := x 0) (b := x 1) (c := x 2)
      hq (hw 1) (hw 2) (hw 3) hs
    refine ⟨t,?_⟩
    simpa [signCenters,α,Fin.sum_univ_four,Fin.sum_univ_three,hhalf,
      Matrix.vecHead,Matrix.vecTail,add_assoc] using ht

/-- A scalar budget controls the weighted average radius in every finite dimension. -/
private theorem vector_power_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*(lpNorm q (fun j => (signCenters a b c i j-h j)/2))^q) ≤ k := by
  classical
  obtain ⟨α,hα,hαsum,hscalar⟩ := hbudget
  let x (i : ι) : Fin 3 → ℝ := fun j => ![a,b,c] j i
  choose h hh using fun i : ι => hscalar (x i)
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hcoord (j : ι) : (∑ i, w i*moment q (v i j)) ≤ ∑ i, α i*moment q (x j i) := by
    have he (i : Fin 4) : signCenters a b c i j = signCenters (x j 0) (x j 1) (x j 2) i := by
      fin_cases i <;> rfl
    simp_rw [v,he]
    exact hh j
  have hmass (i : Fin 4) : lpNorm q (v i)^q = ∑ j, moment q (v i j) := by
    simpa only [moment,Real.norm_eq_abs] using lpNorm_rpow (by positivity : 0 < q) (v i)
  have hpower : (∑ i, w i*lpNorm q (v i)^q) ≤ k := by
    simp_rw [hmass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => hcoord j).trans ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, α j*1 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hn j) (hα j)
      _ ≤ k := by simpa only [mul_one] using hαsum
  exact ⟨h,hpower⟩

private theorem vector_weighted_budget {ι : Type*} [Fintype ι] {q k : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    ∃ h : ι → ℝ,
      (∑ i, w i*lpNorm q (fun j => (signCenters a b c i j-h j)/2)) ≤ k^(1/q) := by
  obtain ⟨h,hpower⟩ := vector_power_budget hq hw hsum hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have hmean := Real.arith_mean_le_rpow_mean Finset.univ w (fun i => lpNorm q (v i))
    (fun i _ => hw i) hsum (fun i _ => lpNorm_nonneg q (v i)) hq
  have hpos : 0 ≤ ∑ i, w i*lpNorm q (v i)^q :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (lpNorm_nonneg q _) _)
  exact ⟨h,hmean.trans (Real.rpow_le_rpow hpos hpower (by positivity))⟩

private theorem pair_support_identity {ι : Type*} [Fintype ι]
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) (a b c h : ι → ℝ) :
    (∑ i, ∑ j, ((signCenters a b c i j-h j)/2)*f i j) =
      ∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j)) := by
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  have he (j : ι) :
      (∑ i : Fin 4, v i j*f i j)=
        a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j) := by
    rw [Fin.sum_univ_four]
    change ((a j+b j+c j-h j)/2)*f 0 j+((a j-b j-c j-h j)/2)*f 1 j+
      ((-a j+b j-c j-h j)/2)*f 2 j+((-a j-b j+c j-h j)/2)*f 3 j = _
    linear_combination (-(a j+b j+c j+h j)/2)*(hz j)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he j

private theorem pair_support_from_scalar_budget {ι : Type*} [Fintype ι] {p q k : ℝ}
    (hpq : p.HolderConjugate q) (f : Fin 4 → ι → ℝ)
    (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (w : Fin 4 → ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i=1)
    (hweights : ∀ i, lpNorm p (f i)=S*w i)
    (hbudget : ScalarBudget q w k) (a b c : ι → ℝ)
    (hn : ∀ j, (∑ i, moment q (![a,b,c] j i)) ≤ 1) :
    (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) ≤ S*k^(1/q) := by
  obtain ⟨h,hh⟩ := vector_weighted_budget hpq.symm.lt.le hw hsw hbudget a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  rw [← pair_support_identity f hz a b c h]
  calc
    _ ≤ ∑ i, lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
    _ = S*(∑ i, w i*lpNorm q (v i)) := by
      simp_rw [hweights,mul_assoc,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hS


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

private theorem moment_mul {q r x : ℝ} (hr : 0 ≤ r) :
    moment q (r*x) = r^q*moment q x := by
  unfold moment
  rw [abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg x)]

private theorem balanced_pair_endpoint {q A B t a b : ℝ} (hq : 1 ≤ q)
    (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    A*moment q (t*a)+B*moment q (a+b-t*a) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have hd : 0 < 2-t := by linarith only [ht₁]
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht₁
  let u := (1-t)/(2-t)
  let v := 1/(2-t)
  have hs : u+v=1 := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hJ := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (div_nonneg hn hd.le) (one_div_nonneg.mpr hd.le) hs
  simp only [smul_eq_mul] at hJ
  have he : (2-t)*(u*a+v*b)=a+b-t*a := by
    dsimp [u,v]
    field_simp [hd.ne']
    ring
  have hT : t^q = t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q = (2-t)^(q-1)*(2-t) := by
    have h := Real.rpow_add hd (q-1) 1
    rw [sub_add_cancel,Real.rpow_one] at h
    exact h
  rw [moment_mul ht.le,← he,moment_mul hd.le]
  have hJ' := mul_le_mul_of_nonneg_left hJ (mul_nonneg hB
    (Real.rpow_nonneg hd.le q))
  calc
    _ ≤ A*t^q*moment q a+B*(2-t)^q*(u*moment q a+v*moment q b) := by
      linarith only [hJ']
    _ = _ := by
      rw [hT,hD,show A*(t^(q-1)*t)=(A*t^(q-1))*t by ring,hbalance]
      dsimp only [u,v]
      field_simp [hd.ne']
      ring

private theorem balanced_pair_between {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (ha : a ≤ m) (hb : m ≤ b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  have h0 := balanced_pair_endpoint (a:=a) (b:=b) hq hB ht ht₁ hbalance
  have h1 := balanced_pair_endpoint (a:=b) (b:=a) hq hB ht ht₁ hbalance
  rw [add_comm b a,add_comm (moment q b) (moment q a)] at h1
  by_cases he : a=b
  · have hm : m=a := le_antisymm (he ▸ hb) ha
    rwa [hm]
  have hba : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let v := (m-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha) hba.le
  have hv1 : v ≤ 1 := (div_le_iff₀ hba).mpr (by linarith only [hb])
  have hu : 0 ≤ 1-v := sub_nonneg.mpr hv1
  have hv_eq : v*(b-a)=m-a := by dsimp [v]; field_simp
  have hm : (1-v)*a+v*b=m := by linarith only [hv_eq]
  have h01 : (1-v)* (t*a)+v*(t*b)=t*m := by
    rw [← hm]
    ring
  have h02 : (1-v)*(a+b-t*a)+v*(a+b-t*b)=a+b-t*m := by
    rw [← hm]
    ring
  have hsum : 1-v+v=1 := by ring
  have hC := (moment_convex hq).2 (mem_univ (t*a)) (mem_univ (t*b)) hu hv hsum
  have hD := (moment_convex hq).2 (mem_univ (a+b-t*a)) (mem_univ (a+b-t*b)) hu hv hsum
  simp only [smul_eq_mul,h01] at hC
  simp only [smul_eq_mul,h02] at hD
  have hC' := mul_le_mul_of_nonneg_left hC hA
  have hD' := mul_le_mul_of_nonneg_left hD hB
  have h0' := mul_le_mul_of_nonneg_left h0 hu
  have h1' := mul_le_mul_of_nonneg_left h1 hv
  nlinarith only [hC',hD',h0',h1',
    congrArg (fun z : ℝ => z*(B*(2-t)^(q-1)*(moment q a+moment q b))) hsum]

private theorem balanced_sorted_pair {q A B t a b m : ℝ} (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1))
    (hlo : min a b ≤ m) (hhi : m ≤ max a b) :
    A*moment q (t*m)+B*moment q (a+b-t*m) ≤
      B*(2-t)^(q-1)*(moment q a+moment q b) := by
  rcases le_total a b with h | h
  · exact balanced_pair_between hq hA hB ht ht₁ hbalance
      (by rwa [min_eq_left h] at hlo) (by rwa [max_eq_right h] at hhi)
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    have h' := balanced_pair_between (a:=b) (b:=a) (m:=m) hq hA hB ht ht₁ hbalance hlo hhi
    rwa [add_comm b a,add_comm (moment q b) (moment q a)] at h'

private theorem balanced_median_budget {q t : ℝ} (hq : 1 ≤ q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i=1) (hB : 0 < 1-w 0) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hbalance : w 0*t^(q-1)=(1-w 0)*(2-t)^(q-1)) :
    ScalarBudget q w (2*(1-w 0)*(2-t)^(q-1)) := by
  let B := 1-w 0
  let C := (2-t)^(q-1)
  let α : Fin 3 → ℝ := ![C*(w 2+w 3),C*(w 1+w 3),C*(w 1+w 2)]
  have hC : 0 ≤ C := by
    exact Real.rpow_nonneg (by linarith only [ht₁]) _
  have hs : w 1+w 2+w 3=B := by
    rw [Fin.sum_univ_four] at hsum
    dsimp only [B]
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact mul_nonneg hC (add_nonneg (hw _) (hw _))
  · rw [Fin.sum_univ_three]
    change C*(w 2+w 3)+C*(w 1+w 3)+C*(w 1+w 2) ≤ 2*B*C
    nlinarith only [congrArg (fun z : ℝ => C*z) hs]
  · intro x
    obtain ⟨m,hab,hac,hbc⟩ := median_exists (x 0) (x 1) (x 2)
    let a := x 0
    let b := x 1
    let c := x 2
    refine ⟨a+b+c-2*t*m,?_⟩
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    change w 0*moment q ((a+b+c-(a+b+c-2*t*m))/2) +
      w 1*moment q ((a-b-c-(a+b+c-2*t*m))/2) +
      w 2*moment q ((-a+b-c-(a+b+c-2*t*m))/2) +
      w 3*moment q ((-a-b+c-(a+b+c-2*t*m))/2) ≤
        C*(w 2+w 3)*moment q a+C*(w 1+w 3)*moment q b+C*(w 1+w 2)*moment q c
    rw [show (a+b+c-(a+b+c-2*t*m))/2 = t*m by ring,
      show (a-b-c-(a+b+c-2*t*m))/2 = -(b+c-t*m) by ring,
      show (-a+b-c-(a+b+c-2*t*m))/2 = -(a+c-t*m) by ring,
      show (-a-b+c-(a+b+c-2*t*m))/2 = -(a+b-t*m) by ring]
    simp only [moment_even]
    have h1 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hbc.1 hbc.2
    have h2 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hac.1 hac.2
    have h3 := balanced_sorted_pair hq (hw 0) hB.le ht ht₁ hbalance hab.1 hab.2
    have m1 := mul_le_mul_of_nonneg_left h1 (hw 1)
    have m2 := mul_le_mul_of_nonneg_left h2 (hw 2)
    have m3 := mul_le_mul_of_nonneg_left h3 (hw 3)
    refine le_of_mul_le_mul_left ?_ hB
    linear_combination (norm := dsimp [a,b,c,C,B] <;> ring <;> norm_num) m1+m2+m3+
      (- w 0*moment q (t*m)) * hs

private theorem rpow_balance_exists {q A B : ℝ} (hq : 1 < q)
    (hB : 0 < B) (hBA : B ≤ A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ A*t^(q-1)=B*(2-t)^(q-1) := by
  let r := q-1
  have hr : 0 < r := by dsimp [r]; linarith only [hq]
  have hA : 0 < A := hB.trans_le hBA
  let a := A^(1/r)
  let b := B^(1/r)
  have ha : 0 < a := Real.rpow_pos_of_pos hA _
  have hb : 0 < b := Real.rpow_pos_of_pos hB _
  have hba : b ≤ a := Real.rpow_le_rpow hB.le hBA (by positivity)
  let z := 2/(a+b)
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z*b
  have ht : 0 < t := mul_pos hz hb
  have ht₁ : t ≤ 1 := by
    dsimp [t,z]
    rw [div_mul_eq_mul_div]
    apply (div_le_one (show 0 < a+b by positivity)).2
    linarith only [hba]
  have hrest : 2-t=z*a := by
    dsimp [t,z]
    field_simp [show a+b ≠ 0 by positivity]
    ring
  have ha' : a^r=A := by
    dsimp only [a]
    rw [← Real.rpow_mul hA.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  have hb' : b^r=B := by
    dsimp only [b]
    rw [← Real.rpow_mul hB.le,one_div_mul_cancel hr.ne',Real.rpow_one]
  refine ⟨t,ht,ht₁,?_⟩
  change A*t^r=B*(2-t)^r
  rw [hrest,show t=z*b by rfl,Real.mul_rpow hz.le hb.le,Real.mul_rpow hz.le ha.le,ha',hb']
  ring

private theorem rpow_balance_test {q A B t s : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (ht : 0 < t) (ht' : 0 < 2-t) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hbalance : A*t^(q-1)=B*(2-t)^(q-1)) :
    2*B*(2-t)^(q-1) ≤ A*s^q+B*(2-s)^q := by
  let u := t/2
  let v := (2-t)/2
  have hU : 0 ≤ s/t := div_nonneg hs ht.le
  have hV : 0 ≤ (2-s)/(2-t) := div_nonneg (sub_nonneg.mpr hs') ht'.le
  have hsum : u+v=1 := by dsimp [u,v]; ring
  have hj := (convexOn_rpow hq).2 hU hV (by dsimp [u]; positivity)
    (div_nonneg ht'.le (by norm_num)) hsum
  have he : u*(s/t)+v*((2-s)/(2-t))=1 := by dsimp [u,v]; field_simp [ht.ne',ht'.ne']; ring
  simp only [smul_eq_mul] at hj
  dsimp only [v] at he
  rw [he,Real.one_rpow] at hj
  have hT : t^q=t^(q-1)*t := by
    have hh := Real.rpow_add ht (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hD : (2-t)^q=(2-t)^(q-1)*(2-t) := by
    have hh := Real.rpow_add ht' (q-1) 1
    rwa [sub_add_cancel,Real.rpow_one] at hh
  have hA0 : 0 < t^(q-1) := Real.rpow_pos_of_pos ht _
  have hB0 : 0 < (2-t)^(q-1) := Real.rpow_pos_of_pos ht' _
  have hF := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*B*(2-t)^(q-1) by positivity)
  rw [Real.div_rpow hs ht.le,Real.div_rpow (sub_nonneg.mpr hs') ht'.le,hT,hD] at hF
  calc
    _ ≤ 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t))+
      v*((2-s)^q/((2-t)^(q-1)*(2-t)))) := by simpa only [mul_one] using hF
    _ = _ := by
      have hsimp : 2*(A*t^(q-1))*(u*(s^q/(t^(q-1)*t)))=A*s^q := by
        dsimp [u]
        field_simp [hA0.ne',ht.ne']
      rw [mul_add]
      have hleft : 2*B*(2-t)^(q-1)*(u*(s^q/(t^(q-1)*t)))= A*s^q := by
        rw [show 2*B*(2-t)^(q-1)=2*(A*t^(q-1)) by simpa only [mul_assoc] using congrArg (fun x : ℝ => 2*x) hbalance.symm]
        exact hsimp
      have hright : 2*B*(2-t)^(q-1)*(v*((2-s)^q/((2-t)^(q-1)*(2-t))))=B*(2-s)^q := by
        dsimp [v]
        field_simp [hB0.ne',ht'.ne']
      rw [hleft,hright]

private theorem ScalarBudget.mono {q k l : ℝ} {w : Fin 4 → ℝ} (h : ScalarBudget q w k) (hkl : k ≤ l) :
    ScalarBudget q w l := by
  obtain ⟨a,ha,hbound,hall⟩ := h
  exact ⟨a,ha,hbound.trans hkl,hall⟩

/-- With one weight at least one half, the scalar budget is at most the moment of its binary test. -/
private theorem heavy_weight_budget {q s : ℝ} (hq : 1 < q)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1)
    (hh : 1/2 ≤ w 0) (hne : w 0 < 1) (hs : 0 ≤ s) (htwo : s ≤ 2) :
    ScalarBudget q w (w 0*s^q+(1-w 0)*(2-s)^q) := by
  have hB : 0 < 1-w 0 := sub_pos.mpr hne
  obtain ⟨t,ht,ht₁,htb⟩ := rpow_balance_exists hq hB (by linarith only [hh])
  apply (balanced_median_budget hq.le hw hsum hB ht ht₁ htb).mono
  exact rpow_balance_test hq.le hB.le ht (by linarith only [ht₁]) hs htwo htb



end HlawkaSchatten.Threshold

end

section

open scoped BigOperators NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false







private theorem factor_pos {K : ℝ} (hK : 1 ≤ K) (i : Fin 4) : 0 < sharpWeightFactor K i := by
  unfold sharpWeightFactor
  split <;> linarith only [hK]

private theorem opt_weights_positive_mass {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    0 < weightedMass p q K f := by
  have hnonneg (i : Fin 4) : 0 ≤ weightedFrequency p K f i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hsum : ∑ i, weightedFrequency p K f i = 1 := by
    unfold weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hsome : ∃ i, 0 < weightedFrequency p K f i := by
    by_contra! hc
    have h := Finset.sum_nonpos (s:=Finset.univ) fun i _ => hc i
    rw [hsum] at h
    norm_num at h
  obtain ⟨i,hi⟩ := hsome
  have hscale (i : Fin 4) : 0 < weightedScale K i :=
    div_pos (by linarith only [hK]) (factor_pos hK i)
  unfold weightedMass
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hnonneg j) (Real.rpow_nonneg (hscale j).le _))
    ⟨i,Finset.mem_univ _,mul_pos hi (Real.rpow_pos_of_pos (hscale i) _)⟩

private theorem transformedWeights_probability {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    (∀ i, 0 ≤ transformedWeights p q K f i) ∧ (∑ i, transformedWeights p q K f i)=1 := by
  have hZ : 0 < weightedMass p q K f := opt_weights_positive_mass hK f hS
  constructor
  · intro i
    have hfac := factor_pos hK i
    have hK0 : 0 < K := by linarith only [hK]
    have hN := lpNorm_nonneg p (f i)
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hfac.le hN) hS.le)
      (Real.rpow_nonneg (div_nonneg hK0.le hfac.le) q)) hZ.le
  · unfold transformedWeights
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

private theorem transformed_budget_cap {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) :
    1/weightedMass p q K f =
      transformedWeights p q K f 0*(1/K)^q +
      (1-transformedWeights p q K f 0)*(2-1/K)^q := by
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hpos : 0 < K := by linarith only [hK]
  have hscale (i : Fin 4) : 0 < s i := div_pos hpos (factor_pos hK i)
  have hs : ∑ i, freq i=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hW := (transformedWeights_probability (q:=q) hK f hS).2
  change (∑ i, w i)=1 at hW
  have hitem (i : Fin 4) : w i*(1/s i)^q = freq i/Z := by
    change freq i*(s i)^q/Z*(1/s i)^q = freq i/Z
    rw [Real.div_rpow (by norm_num) (hscale i).le,Real.one_rpow]
    field_simp [hZ.ne',(Real.rpow_pos_of_pos (hscale i) q).ne']
  have hcenter : 1/s 0=1/K := by simp [s,weightedScale,sharpWeightFactor]
  have hother (i : Fin 4) (hi : i≠0) : 1/s i=2-1/K := by
    simp only [s,weightedScale,sharpWeightFactor,if_neg hi]
    field_simp [hpos.ne', (factor_pos hK i).ne'] <;> ring
  have hh : (∑ i, w i*(1/s i)^q)=1/Z := by
    simp_rw [hitem]
    rw [← Finset.sum_div,hs]
  rw [Fin.sum_univ_four] at hh hW
  rw [hcenter,hother 1 (by decide),hother 2 (by decide),hother 3 (by decide)] at hh
  change _ = w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
  linarith only [hh,congrArg (fun z : ℝ => z*(2-1/K)^q) hW]

private theorem norming_direction_exists {ι : Type*} [Fintype ι]
    {p q : ℝ} (hpq : p.HolderConjugate q) (x : ι → ℝ) :
    ∃ a : ι → ℝ, (∑ j, moment q (a j)) ≤ 1 ∧
      (∑ j, a j*x j)=lpNorm p x := by
  let v (i : ι) : ℝ≥0 := ⟨|x i|,abs_nonneg _⟩
  obtain ⟨g,hg,hG⟩ := (NNReal.isGreatest_Lp Finset.univ v hpq).1
  let a (i : ι) : ℝ := if 0 ≤ x i then (g i : ℝ) else -(g i : ℝ)
  have habs (i : ι) : |a i|=(g i : ℝ) := by
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [a,h,abs_of_nonneg (NNReal.coe_nonneg _)]
  have hmul (i : ι) : a i*x i=(v i : ℝ)*(g i : ℝ) := by
    change a i*x i= |x i| * (g i : ℝ)
    by_cases h : 0 ≤ x i
    · simp [a,h,abs_of_nonneg h,mul_comm]
    · have hh := lt_of_not_ge h
      simp [a,h,abs_of_neg hh,mul_comm]
  refine ⟨a,?_,?_⟩
  · unfold moment
    simp_rw [habs]
    exact_mod_cast hg
  · simp_rw [hmul]
    have hG' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hG
    simp only [NNReal.coe_rpow,NNReal.coe_sum,NNReal.coe_mul] at hG'
    have hv (i : ι) : (v i : ℝ)=|x i| := rfl
    simp_rw [hv] at hG' ⊢
    simpa only [lpNorm,Real.norm_eq_abs] using hG'

/-- A scalar budget at the transformed weights certifies the weighted sum of the three pair norms. -/
private theorem sharp_pairs_of_transformed_budget {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hS : 0 < weightedRows p K f)
    (hb : ScalarBudget q (transformedWeights p q K f) (1/weightedMass p q K f)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  classical
  have hK0 : 0 < K := by linarith only [hK]
  let S := weightedRows p K f
  let Z := weightedMass p q K f
  let freq (i : Fin 4) := weightedFrequency p K f i
  let s (i : Fin 4) := weightedScale K i
  let w (i : Fin 4) := transformedWeights p q K f i
  have hZ : 0 < Z := opt_weights_positive_mass hK f hS
  have hfreq (i : Fin 4) : 0 ≤ freq i :=
    div_nonneg (mul_nonneg (factor_pos hK i).le (lpNorm_nonneg p _)) hS.le
  have hfreq_sum : (∑ i, freq i)=1 := by
    unfold freq weightedFrequency
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hscale (i : Fin 4) : 0 < s i := div_pos hK0 (factor_pos hK i)
  have hw := transformedWeights_probability (q:=q) hK f hS
  obtain ⟨a,ha,ha'⟩ := norming_direction_exists hpq (f 0+f 1)
  obtain ⟨b,hb',hb''⟩ := norming_direction_exists hpq (f 0+f 2)
  obtain ⟨c,hc,hc'⟩ := norming_direction_exists hpq (f 0+f 3)
  have hn (j : Fin 3) : (∑ i, moment q (![a,b,c] j i))≤1 := by
    fin_cases j
    · exact ha
    · exact hb'
    · exact hc
  obtain ⟨h,hh⟩ := vector_power_budget hpq.symm.lt.le hw.1 hw.2 hb a b c hn
  let v (i : Fin 4) (j : ι) := (signCenters a b c i j-h j)/2
  let d (i : Fin 4) := s i*lpNorm q (v i)
  have hd (i : Fin 4) : 0 ≤ d i := mul_nonneg (hscale i).le (lpNorm_nonneg q _)
  have hPower : (∑ i, freq i*(d i)^q)≤1 := by
    change (∑ i, w i*(lpNorm q (v i))^q)≤1/Z at hh
    have hterm (i : Fin 4) : Z*(w i*(lpNorm q (v i))^q)=freq i*(d i)^q := by
      dsimp only [d]
      rw [Real.mul_rpow (hscale i).le (lpNorm_nonneg q _)]
      change Z*(freq i*(s i)^q/Z*(lpNorm q (v i))^q)=_
      field_simp [hZ.ne']
    simp_rw [← hterm]
    rw [← Finset.mul_sum]
    calc
      _ ≤ Z*(1/Z) := mul_le_mul_of_nonneg_left hh hZ.le
      _ = 1 := by field_simp [hZ.ne']
  have hm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ freq d
    (fun i _ => hfreq i) hfreq_sum (fun i _ => hd i) hpq.symm.lt.le
  have hfinal := (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun i _ => mul_nonneg (hfreq i) (hd i))
    (by norm_num : (0:ℝ) ≤ 1) hpq.symm.pos).mp (by simpa only [Real.one_rpow] using hm.trans hPower)
  have hterm (i : Fin 4) : K*lpNorm p (f i)*lpNorm q (v i)=S*(freq i*d i) := by
    dsimp only [freq,weightedFrequency,d,s,weightedScale]
    field_simp [hS.ne',(factor_pos hK i).ne'] <;> rfl
  have hPair := pair_support_identity f hz a b c h
  change (∑ i, ∑ j, v i j*f i j) =
      (∑ j, (a j*(f 0 j+f 1 j)+b j*(f 0 j+f 2 j)+c j*(f 0 j+f 3 j))) at hPair
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hPair
  change (∑ i, ∑ j, v i j*f i j) = (∑ j, a j*(f 0+f 1) j)+(∑ j, b j*(f 0+f 2) j)+
    (∑ j, c j*(f 0+f 3) j) at hPair
  rw [ha',hb'',hc'] at hPair
  rw [← hPair, Finset.mul_sum]
  calc
    _ ≤ ∑ i, K*lpNorm p (f i)*lpNorm q (v i) := by
      apply Finset.sum_le_sum
      intro i _
      have H := Real.inner_le_Lp_mul_Lq Finset.univ (v i) (f i) hpq.symm
      have H' : (∑ j, v i j*f i j)≤lpNorm p (f i)*lpNorm q (v i) := by
        simpa only [lpNorm,Real.norm_eq_abs,mul_comm] using H
      exact (mul_le_mul_of_nonneg_left H' hK0.le).trans_eq (mul_assoc _ _ _).symm
    _ ≤ S := by
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfinal hS.le


end HlawkaSchatten.Threshold

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.Threshold

private theorem frequency_power_factor {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f) (i : Fin 4) :
    weightedFrequency p K f i*weightedScale K i^q =
      (K^q/weightedRows p K f)*(lpNorm p (f i)*(sharpWeightFactor K i)^(1-q)) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hf := factor_pos hK i
  unfold weightedFrequency weightedScale
  rw [Real.div_rpow hK0 hf.le,Real.rpow_sub hf 1 q,Real.rpow_one]
  field_simp [hS.ne',(Real.rpow_pos_of_pos hf q).ne'] <;> ring

private theorem largest_transformed_weight {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hK : 1 ≤ K) (f : Fin 4 → ι → ℝ) (hS : 0 < weightedRows p K f)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) :
    transformedWeights p q K f 0 =
      lpNorm p (f 0)/(lpNorm p (f 0)+(2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))) := by
  let R := K^q/weightedRows p K f
  let A := (2*K-1)^(1-q)
  let B := lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)
  have hR : 0 < R := div_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hS
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith only [hK]) _
  have hZ : weightedMass p q K f = R*(lpNorm p (f 0)+A*B) := by
    unfold weightedMass
    simp_rw [frequency_power_factor hK f hS]
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),Real.one_rpow,mul_one]
    dsimp only [A,B,R]
    ring
  have hd : 0 < lpNorm p (f 0)+A*B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) (mul_pos hA hrest)
  unfold transformedWeights
  rw [frequency_power_factor hK f hS,hZ]
  simp only [sharpWeightFactor,ite_true,if_pos rfl,Real.one_rpow,mul_one]
  change (R*lpNorm p (f 0))/(R*(lpNorm p (f 0)+A*B)) =
    lpNorm p (f 0)/(lpNorm p (f 0)+A*B)
  field_simp [hR.ne',hd.ne'] <;> ring

/-- The case in which the transformed weight of the distinguished vector is at least one half. -/
private theorem sharp_pairs_of_unbalanced_norms {ι : Type*} [Fintype ι]
    {p q K : ℝ} (hpq : p.HolderConjugate q) (hK : 1 ≤ K)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0)
    (hrest : 0 < lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
    (hunbalanced : (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)) ≤ lpNorm p (f 0)) :
    K*(lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)) ≤ weightedRows p K f := by
  have hS : 0 < weightedRows p K f := by
    unfold weightedRows
    rw [Fin.sum_univ_four]
    simp only [sharpWeightFactor,ite_true,if_pos rfl,if_neg (by decide : (1:Fin 4)≠0),
      if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠0),one_mul]
    have hf := mul_pos (by linarith only [hK] : 0 < 2*K-1) hrest
    nlinarith only [hf,lpNorm_nonneg p (f 0)]
  let w := transformedWeights p q K f
  have hw := transformedWeights_probability (q:=q) hK f hS
  have he := largest_transformed_weight hK f hS hrest (q:=q)
  let B := (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
  let N := lpNorm p (f 0)
  have hB : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith only [hK]) _) hrest
  have hd : 0 < N+B := add_pos_of_nonneg_of_pos (lpNorm_nonneg _ _) hB
  change w 0=N/(N+B) at he
  have hw0 : 1/2 ≤ w 0 := by
    rw [he,le_div_iff₀ hd]
    have h : B ≤ N := hunbalanced
    linarith only [h]
  have hw1 : w 0 < 1 := by
    rw [he,div_lt_iff₀ hd,one_mul]
    linarith only [hB]
  have hs : 0 ≤ 1/K := one_div_nonneg.mpr (by linarith only [hK])
  have ht : 1/K ≤ 2 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hK).trans (by norm_num)
  have hBudget := heavy_weight_budget hpq.symm.lt hw.1 hw.2 hw0 hw1 hs ht
  rw [← transformed_budget_cap (q:=q) hK f hS] at hBudget
  exact sharp_pairs_of_transformed_budget hpq hK f hz hS hBudget

/-- The light transformed weights retain the upper bounds on the individual row norms. -/
private theorem transformedWeights_light_domain {ι : Type*} [Fintype ι] {p q K : ℝ}
    (hK : 1≤K) (f : Fin 4 → ι → ℝ) (hS : 0<weightedRows p K f)
    (hrest : 0<lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))
    (hmax : ∀ i : Fin 4, i≠0 → lpNorm p (f i)≤lpNorm p (f 0))
    (hlight : lpNorm p (f 0) <
      (2*K-1)^(1-q)*(lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3))) :
    let w := transformedWeights p q K f
    w 0<1/2 ∧ ∀ i : Fin 4, i≠0 → w i≤(2*K-1)^(1-q)*w 0 := by
  intro w
  let A := (2*K-1)^(1-q)
  let N := lpNorm p (f 0)
  let B := lpNorm p (f 1)+lpNorm p (f 2)+lpNorm p (f 3)
  let C := (K^q/weightedRows p K f)/weightedMass p q K f
  have hA : 0<A := Real.rpow_pos_of_pos (by linarith only [hK]) _
  have hB : 0<A*B := mul_pos hA hrest
  have hN : 0≤N := lpNorm_nonneg _ _
  have hsum : 0<N+A*B := add_pos_of_nonneg_of_pos hN hB
  have hC : 0<C := div_pos (div_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK) _) hS)
    (opt_weights_positive_mass hK f hS)
  have hex : w 0=N/(N+A*B) := largest_transformed_weight hK f hS hrest
  constructor
  · rw [hex,div_lt_iff₀ hsum]
    change N<A*B at hlight
    linarith only [hlight]
  · intro i hi
    have he (j : Fin 4) : w j=C*(lpNorm p (f j)*(sharpWeightFactor K j)^(1-q)) := by
      dsimp only [w,C,transformedWeights]
      rw [frequency_power_factor hK f hS]
      ring
    rw [he i,he 0]
    simp only [sharpWeightFactor,if_neg hi,ite_true,Real.one_rpow,mul_one]
    change C*(lpNorm p (f i)*A) ≤ A*(C*N)
    rw [show A*(C*N)=C*(N*A) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax i hi) hA.le) hC.le


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem coordinateNorm_sum_le {ι κ : Type*} [Fintype ι] {p : ℝ} (hp : 1≤p)
    (s : Finset κ) (f : κ → ι → ℝ) :
    lpNorm p (∑ k ∈ s,f k) ≤ ∑ k ∈ s,lpNorm p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_zero (zero_lt_one.trans_le hp)]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (lpNorm_add hp _ _).trans (add_le_add_right ih _)

private theorem row_norm_at_most_half {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1≤p)
    (f : Fin 4 → ι → ℝ) (hsum : ∑ i,f i=0) (i : Fin 4) :
    2*lpNorm p (f i)≤∑ j,lpNorm p (f j) := by
  let rest := (Finset.univ : Finset (Fin 4)).erase i
  have hvec : (∑ j ∈ rest,f j)+f i=0 := by
    exact (Finset.sum_erase_add _ f (Finset.mem_univ i)).trans hsum
  have hi : f i= -(∑ j ∈ rest,f j) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using hvec
  have hbound : lpNorm p (f i)≤∑ j ∈ rest,lpNorm p (f j) := by
    rw [hi,lpNorm_neg]
    exact coordinateNorm_sum_le hp rest f
  have htotal : (∑ j ∈ rest,lpNorm p (f j))+lpNorm p (f i)=∑ j,lpNorm p (f j) := by
    exact Finset.sum_erase_add _ (fun j => lpNorm p (f j)) (Finset.mem_univ i)
  linarith only [hbound,htotal]

private theorem ordinary_pairs_of_scalar_budgets {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbudget : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,w i≤1/2) → ScalarBudget q w 1)
    (f : Fin 4 → ι → ℝ) (hz : ∀ j, f 0 j+f 1 j+f 2 j+f 3 j=0) :
    lpNorm p (f 0+f 1)+lpNorm p (f 0+f 2)+lpNorm p (f 0+f 3)≤∑ i,lpNorm p (f i) := by
  let total := ∑ i,lpNorm p (f i)
  have hnorm (i : Fin 4) : lpNorm p (f i)≤total :=
    Finset.single_le_sum (fun j _ => lpNorm_nonneg p (f j)) (Finset.mem_univ i)
  have hvec : ∑ i,f i=0 := by
    ext j
    simpa only [Fin.sum_univ_four,Pi.add_apply,Pi.zero_apply] using hz j
  rcases le_or_gt total 0 with htotal | htotal
  · have hpair (i : Fin 4) : lpNorm p (f 0+f i)≤0 := by
      have H := lpNorm_add hpq.lt.le (f 0) (f i)
      linarith only [H,hnorm 0,hnorm i,htotal]
    have hn : 0≤total := Finset.sum_nonneg fun i _ => lpNorm_nonneg p (f i)
    linarith only [hpair 1,hpair 2,hpair 3,hn]
  have hfac (i : Fin 4) : sharpWeightFactor 1 i=1 := by norm_num [sharpWeightFactor]
  have hscale (i : Fin 4) : weightedScale 1 i=1 := by simp [weightedScale,hfac]
  have hrows : weightedRows p 1 f=total := by simp [weightedRows,hfac,total]
  have hfreq (i : Fin 4) : weightedFrequency p 1 f i=lpNorm p (f i)/total := by
    simp [weightedFrequency,hfac,hrows]
  have hmass : weightedMass p q 1 f=1 := by
    simp only [weightedMass,hfreq,hscale,Real.one_rpow,mul_one,← Finset.sum_div]
    change total/total=1
    exact div_self htotal.ne'
  let w := transformedWeights p q 1 f
  have hw' (i : Fin 4) : w i=lpNorm p (f i)/total := by
    simp [w,transformedWeights,hfreq,hscale,hmass]
  have hwHalf (i : Fin 4) : w i≤1/2 := by
    rw [hw',div_le_iff₀ htotal]
    have h := row_norm_at_most_half hpq.lt.le f hvec i
    change 2*lpNorm p (f i)≤total at h
    linarith only [h]
  have hrowsPos := hrows.symm ▸ htotal
  obtain ⟨hw,hWSum⟩ := transformedWeights_probability (q:=q) (by norm_num : (1:ℝ)≤1) f hrowsPos
  have hb := hbudget w hw hWSum hwHalf
  have hb' : ScalarBudget q w (1/weightedMass p q 1 f) := by simpa [hmass] using hb
  simpa only [one_mul,hrows,total] using
    sharp_pairs_of_transformed_budget hpq (by norm_num : (1:ℝ)≤1) f hz hrowsPos hb'

private theorem ordinary_hlawka_of_scalar_budgets {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hbudget : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ i,w i≤1/2) → ScalarBudget q w 1)
    (x y z : ι → ℝ) :
    0≤hlawkaDeficit p 1 x y z := by
  let f : Fin 4 → ι → ℝ := ![-(x+y+z),x,y,z]
  have f0 : f 0=-(x+y+z) := rfl
  have f1 : f 1=x := rfl
  have f2 : f 2=y := rfl
  have f3 : f 3=z := rfl
  have hz (j : ι) : f 0 j+f 1 j+f 2 j+f 3 j=0 := by
    rw [f0,f1,f2,f3]
    simp only [Pi.neg_apply,Pi.add_apply]
    ring
  have h := ordinary_pairs_of_scalar_budgets hpq hbudget f hz
  have hP1 : f 0+f 1=-(y+z) := by rw [f0,f1]; abel
  have hP2 : f 0+f 2=-(x+z) := by rw [f0,f2]; abel
  have hP3 : f 0+f 3=-(x+y) := by rw [f0,f3]; abel
  rw [hP1,hP2,hP3] at h
  simp only [lpNorm_neg,Fin.sum_univ_four,f0,f1,f2,f3] at h
  rw [hlawkaDeficit_eq]
  simp only [one_mul,pairGapSum,pairGap,tripleGap]
  linarith only [h]


end HlawkaSchatten.Threshold

end

section

open MeasureTheory Set Filter
open scoped BigOperators Topology NNReal

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false

private theorem ordinary_Hlawka_iff {E : Type*} [Add E] (N : E → ℝ) :
    HasHlawkaConstant N 1 ↔ ∀ x y z,
      N (x+y)+N (x+z)+N (y+z)≤N x+N y+N z+N (x+y+z) := by
  unfold HasHlawkaConstant tripleGap pairGapSum pairGap
  constructor <;> intro h x y z <;> have H := h x y z <;> linarith only [H]


private theorem subordinatedKernel_eq {α β s t : ℝ} (hα : 0<α) (ht : 0<t) :
    subordinatedKernel α β s t=t^(α-1)*laplacePowerKernel (β/α) s (t^α) := by
  have hp : α-1+α*(-(β/α)-1)=-β-1 := by field_simp; ring
  unfold subordinatedKernel laplacePowerKernel
  rw [mul_left_comm,← Real.rpow_mul ht.le,← Real.rpow_add ht,hp]

private theorem integrable_subordinatedKernel {α β s : ℝ} (hα : 0<α) (hβ : 0<β/α)
    (hβ₁ : β/α<1) (hs : 0≤s) : IntegrableOn (subordinatedKernel α β s) (Ioi 0) := by
  have hi := (integrableOn_Ioi_comp_rpow_iff' (laplacePowerKernel (β/α) s) hα.ne').mpr
    (laplacePowerKernel_integrable hβ hβ₁ hs)
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hi
  intro t ht
  exact (subordinatedKernel_eq hα ht).symm

private theorem integral_subordinatedKernel {α β s : ℝ} (hα : 0<α) (hβ : 0<β/α) (hs : 0≤s) :
    (∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=
      (laplacePowerMass (β/α)/α)*s^(β/α) := by
  have H := integral_comp_rpow_Ioi_of_pos (g:=laplacePowerKernel (β/α) s) hα
  have hI : α*(∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=s^(β/α)*laplacePowerMass (β/α) := by
    rw [← integral_const_mul,← integral_laplacePowerKernel hβ hs,← H]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [subordinatedKernel_eq hα ht,smul_eq_mul,mul_assoc]
  apply (mul_left_cancel₀ hα.ne')
  rw [hI]
  field_simp


private theorem gridCoeff_nonneg {ι : Type*} (p : ℝ) (n : ℕ) (x : ι → ℝ)
    (i : ι × LaplaceGrid n) : 0≤gridCoeff p n x i :=
  mul_nonneg (gridAbscissa_pos n i.2).le (Real.rpow_nonneg (abs_nonneg _) _)


private theorem gridTwist_norm {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0<p)
    (n : ℕ) (a : ι × LaplaceGrid n → ℕ) (x : ι → ℝ) :
    lpNorm p (gridTwist p n a x)=(poissonSum (gridCoeff p n x) a)^(1/p) := by
  unfold DiagonalConstruction.lpNorm poissonSum
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let u := ∑ j : LaplaceGrid n,gridAbscissa n j*(a (i,j):ℝ)
  have hu : 0≤u := Finset.sum_nonneg fun j _ =>
    mul_nonneg (gridAbscissa_pos n j).le (Nat.cast_nonneg _)
  change ‖u^(1/p)*x i‖^p = _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu _),
    Real.mul_rpow (Real.rpow_nonneg hu _) (abs_nonneg _),← Real.rpow_mul hu,
    one_div_mul_cancel hp.ne',Real.rpow_one]
  simp only [u,gridCoeff,Finset.sum_mul,mul_right_comm]


private theorem gridGauge_Hlawka {ι : Type*} [Fintype ι] {p α : ℝ} (hp : 1<p)
    (H : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) 1) (n : ℕ) :
    HasHlawkaConstant (gridGauge p α n : (ι → ℝ) → ℝ) 1 := by
  apply (ordinary_Hlawka_iff _).mpr
  intro x y z
  let μ := poissonFamily (fun i : ι × LaplaceGrid n => gridRate α n i.2)
  let G (v : ι → ℝ) (a : ι × LaplaceGrid n → ℕ) := (poissonSum (gridCoeff p n v) a)^(1/p)
  have hg (v : ι → ℝ) : Integrable (G v) μ := by
    apply integrable_poisson_sum_rpow _ (by positivity) _ (gridCoeff_nonneg p n v)
    exact (div_le_one (zero_lt_one.trans hp)).mpr hp.le
  have hc : 0≤laplacePowerMass (1/p) :=
    (laplacePowerMass_pos (by positivity) ((div_lt_one (zero_lt_one.trans hp)).mpr hp)).le
  have hpoint (a : ι × LaplaceGrid n → ℕ) : G (x+y) a+G (x+z) a+G (y+z) a≤
      G x a+G y a+G z a+G (x+y+z) a := by
    simp only [G,← gridTwist_norm (zero_lt_one.trans hp)]
    have ht (u v : ι → ℝ) : gridTwist p n a (u+v)=gridTwist p n a u+gridTwist p n a v := by
      funext i
      simp only [gridTwist,Pi.add_apply,mul_add]
    simp only [ht]
    exact (ordinary_Hlawka_iff _).mp H _ _ _
  have Hi := integral_mono (((hg (x+y)).add (hg (x+z))).add (hg (y+z)))
    ((((hg x).add (hg y)).add (hg z)).add (hg (x+y+z))) hpoint
  rw [integral_add' ((hg (x+y)).add (hg (x+z))) (hg (y+z)),
    integral_add' (((hg x).add (hg y)).add (hg z)) (hg (x+y+z)),
    integral_add' (hg (x+y)) (hg (x+z)),integral_add' ((hg x).add (hg y)) (hg z),
    integral_add' (hg x) (hg y)] at Hi
  simpa only [add_mul,gridGauge] using mul_le_mul_of_nonneg_right Hi hc

private theorem gridGauge_integral {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1<p)
    (α : ℝ) (n : ℕ) (x : ι → ℝ) :
    gridGauge p α n x=
      ∫ t in Ioi (0:ℝ), (1-Real.exp (-(∑ i,gridBernstein α (t*|x i|^p) n)))*t^(-(1/p)-1) := by
  unfold gridGauge
  rw [poisson_sum_rpow_representation _ (gridCoeff_nonneg p n x) (by positivity)
    ((div_lt_one (zero_lt_one.trans hp)).mpr hp)]
  simp only [Fintype.sum_prod_type,gridBernstein,gridCoeff,← mul_assoc,mul_right_comm]

private theorem gridGauge_converges {ι : Type*} [Fintype ι] {p r : ℝ}
    (hr : 1<r) (hrp : r<p) (x : ι → ℝ) :
    Tendsto (fun n => gridGauge p (r/p) n x) atTop
      (𝓝 ((laplacePowerMass (1/r)/(r/p))*lpNorm r x)) := by
  have hP : 1<p := hr.trans hrp
  have hp : 0<p := zero_lt_one.trans hP
  have hr₀ : 0<r := zero_lt_one.trans hr
  let α := r/p
  let β := 1/p
  have hα : 0<α := div_pos hr₀ hp
  have hα₁ : α<1 := (div_lt_one hp).mpr hrp
  have hratio : β/α=1/r := by dsimp [α,β]; field_simp
  have hβ : 0<β/α := by rw [hratio]; positivity
  have hβ₁ : β/α<1 := by rw [hratio]; exact (div_lt_one hr₀).mpr hr
  let s := ∑ i,|x i|^r
  have hs : 0≤s := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  let B (n : ℕ) (t : ℝ) := ∑ i,gridBernstein α (t*|x i|^p) n
  let K (n : ℕ) (t : ℝ) := (1-Real.exp (-B n t))*t^(-β-1)
  have ht_power (t : ℝ) (ht : 0≤t) : (∑ i,(t*|x i|^p)^α)=s*t^α := by
    have hf (i : ι) : (t*|x i|^p)^α=|x i|^r*t^α := by
      rw [Real.mul_rpow ht (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
        show p*α=r by dsimp [α]; field_simp,mul_comm]
    simp only [hf,s,Finset.sum_mul]
  have hsum (t : ℝ) (ht : 0<t) : Tendsto (fun n => B n t) atTop (𝓝 (s*t^α)) := by
    rw [← ht_power t ht.le]
    exact tendsto_finsetSum _ fun i _ => gridBernstein_tendsto hα hα₁
      (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _))
  have hbounds (n : ℕ) (t : ℝ) (ht : 0<t) : 0≤B n t ∧ B n t≤s*t^α := by
    constructor
    · exact Finset.sum_nonneg fun i _ => gridBernstein_nonneg (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _)) n
    · rw [← ht_power t ht.le]
      exact Finset.sum_le_sum fun i _ => gridBernstein_le_rpow hα hα₁
        (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg _) _)) n
  have hmeas (n : ℕ) : Measurable (K n) := by unfold K B gridBernstein; fun_prop
  have H := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=K) (f:=subordinatedKernel α β s) (subordinatedKernel α β s)
    (fun n => (hmeas n).aestronglyMeasurable) (integrable_subordinatedKernel hα hβ hβ₁ hs)
    (by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨h₁,h₂⟩ := hbounds n t ht
      have hpos := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁))
      unfold K subordinatedKernel
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos (Real.rpow_nonneg ht.le _))]
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h₂)) 1) (Real.rpow_nonneg ht.le _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp (hsum t ht).neg
      exact (hOne.sub hExp).mul_const (t^(-β-1)))
  have hlim : (∫ t in Ioi (0:ℝ),subordinatedKernel α β s t)=
      (laplacePowerMass (1/r)/(r/p))*lpNorm r x := by
    rw [integral_subordinatedKernel hα hβ hs,hratio]
    simp only [α,s,DiagonalConstruction.lpNorm,Real.norm_eq_abs]
  rw [← hlim]
  exact H.congr fun n => (gridGauge_integral hP α n x).symm

/-- A higher real coordinate exponent transfers ordinary Hlawka to all smaller exponents above one. -/
private theorem lp_Hlawka_of_ge {ι : Type*} [Fintype ι] {p r : ℝ} (hr : 1<r) (hrp : r≤p)
    (H : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) 1) :
    HasHlawkaConstant (lpNorm r : (ι → ℝ) → ℝ) 1 := by
  rcases hrp.eq_or_lt with rfl | h
  · exact H
  have hp := hr.trans h
  let c := laplacePowerMass (1/r)/(r/p)
  have hc : 0<c := div_pos (laplacePowerMass_pos (by positivity)
    ((div_lt_one (zero_lt_one.trans hr)).mpr hr)) (by positivity)
  apply (ordinary_Hlawka_iff _).mpr
  intro x y z
  have hv (v : ι → ℝ) := gridGauge_converges hr h v
  have hL := ((hv (x+y)).add (hv (x+z))).add (hv (y+z))
  have hR := (((hv x).add (hv y)).add (hv z)).add (hv (x+y+z))
  have hI := le_of_tendsto_of_tendsto' hL hR fun n =>
    (ordinary_Hlawka_iff _).mp (gridGauge_Hlawka hp H n) x y z
  refine le_of_mul_le_mul_left ?_ hc
  simpa only [mul_add,c] using hI


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec3_two {A : Type*} (a b c : A) : (![a,b,c] : Fin 3 → A) 2=c := rfl
private theorem vec4_two {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 2=c := rfl
private theorem vec4_three {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 3=d := rfl

private theorem zero_first_weight_budget {q : ℝ} {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (h0 : w 0=0) : ScalarBudget q w 1 := by
  let a : Fin 3 → ℝ := ![w 1,w 2,w 3]
  refine ⟨a,?_,?_,?_⟩
  · intro j
    fin_cases j <;> exact hw _
  · rw [Fin.sum_univ_four,h0,zero_add] at hs
    rw [Fin.sum_univ_three]
    exact hs.le
  · intro x
    refine ⟨-(x 0+x 1+x 2),?_⟩
    have h1 : ((x 0-x 1-x 2)- -(x 0+x 1+x 2))/2=x 0 := by ring
    have h2 : ((-x 0+x 1-x 2)- -(x 0+x 1+x 2))/2=x 1 := by ring
    have h3 : ((-x 0-x 1+x 2)- -(x 0+x 1+x 2))/2=x 2 := by ring
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,signCenters,a,Matrix.cons_val_zero,
      Matrix.cons_val_one,vec3_two,vec4_two,vec4_three,
      h0,zero_mul,zero_add,h1,h2,h3]
    exact le_rfl




private theorem walsh_center (i j : Fin 4) (x : Fin 3 → ℝ) :
    signCenters (walshRay i x 0) (walshRay i x 1) (walshRay i x 2) j=
      signCenters (x 0) (x 1) (x 2) (walshEquiv i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,walshEquiv,walshSwap,signCenters,Matrix.vecHead,Matrix.vecTail,
      vec3_two,vec4_two,vec4_three] <;> ring

private theorem walsh_moment (q : ℝ) (i : Fin 4) (j : Fin 3) (x : Fin 3 → ℝ) :
    moment q (walshRay i x j)=moment q (x j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,Matrix.vecHead,Matrix.vecTail,moment_even,vec3_two] <;> rfl

private theorem walsh_equiv_zero (i : Fin 4) : walshEquiv i 0=i := by
  fin_cases i <;> rfl

private theorem scalarBudget_walsh {q k : ℝ} {w : Fin 4 → ℝ} (i : Fin 4)
    (h : ScalarBudget q (w ∘ walshEquiv i) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hcap,h⟩ := h
  refine ⟨a,ha,hcap,?_⟩
  intro x
  obtain ⟨t,ht⟩ := h (walshRay i x)
  refine ⟨t,?_⟩
  simp only [Function.comp_apply,walsh_center,walsh_moment] at ht
  have hsum := (walshEquiv i).sum_comp fun j =>
    w j*moment q ((signCenters (x 0) (x 1) (x 2) j-t)/2)
  rwa [hsum] at ht

private theorem scalarBudget_at_boundary {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) {i : Fin 4}
    (hi : w i=0 ∨ w i=1/2) : ScalarBudget q w 1 := by
  apply scalarBudget_walsh i
  have hs' : (∑ j,(w ∘ walshEquiv i) j)=1 := ((walshEquiv i).sum_comp w).trans hs
  have hw' : ∀ j,0≤(w ∘ walshEquiv i) j := fun j => hw _
  have hzero : (w ∘ walshEquiv i) 0=w i := congrArg w (walsh_equiv_zero i)
  rcases hi with h | h
  · exact zero_first_weight_budget hw' hs' (hzero.trans h)
  · exact half_weight_budget hq hw' hs' (hzero.trans h)

private theorem abs_sq_as_moment (q x : ℝ) : ((x^2)^(q/2))=moment q x := by
  rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg x)]
  congr 1
  push_cast
  ring

private theorem scalar_clarkson_upper {q : ℝ} (hq : 0≤q) (hq₂ : q≤2) (x y : ℝ) :
    moment q (x+y)+moment q (x-y)≤2*(moment q x+moment q y) := by
  have h₀ : 0≤q/2 := div_nonneg hq (by norm_num)
  have h₁ : q/2≤1 := by linarith only [hq₂]
  have hm := (Real.concaveOn_rpow h₀ h₁).2 (x:=(x+y)^2) (y:=(x-y)^2)
    (show (x+y)^2∈Ici (0:ℝ) by rw [mem_Ici]; exact sq_nonneg _)
    (show (x-y)^2∈Ici (0:ℝ) by rw [mem_Ici]; exact sq_nonneg _)
    (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul,abs_sq_as_moment] at hm
  have hmid : (1/2)*(x+y)^2+(1/2)*(x-y)^2=x^2+y^2 := by ring
  rw [hmid] at hm
  have hs := Real.rpow_add_le_add_rpow (sq_nonneg x) (sq_nonneg y) h₀ h₁
  rw [abs_sq_as_moment,abs_sq_as_moment] at hs
  linarith only [hm,hs]

private theorem scalarBudget_uniform {q : ℝ} (hq : 0≤q) (hq₂ : q≤2)
    (hc : 3*(1/2:ℝ)^q≤1) : ScalarBudget q (fun _ => 1/4) 1 := by
  let C := (1/2:ℝ)^q
  refine ⟨fun _ => C,fun _ => Real.rpow_nonneg (by norm_num) _,?_,?_⟩
  · rw [Fin.sum_univ_three]
    linarith only [hc]
  · intro x
    refine ⟨0,?_⟩
    let a := x 0
    let b := x 1
    let c := x 2
    have hp (s : ℝ) : moment q (s/2)=C*moment q s := by
      dsimp [C,moment]
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        show |s|/2=(1/2)*|s| by ring,Real.mul_rpow (by norm_num) (abs_nonneg s)]
    have h1 := scalar_clarkson_upper hq hq₂ (a+b) c
    have h2 := scalar_clarkson_upper hq hq₂ (a-b) c
    have h3 := scalar_clarkson_upper hq hq₂ a b
    have hM : moment q (a+b+c)+moment q (a-b-c)+
        moment q (-a+b-c)+moment q (-a-b+c)≤
          4*(moment q a+moment q b+moment q c) := by
      rw [show -a+b-c= -(a-b+c) by ring,show -a-b+c= -(a+b-c) by ring,
        moment_even,moment_even]
      linarith only [h1,h2,h3]
    have H := mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) q)
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    simp only [signCenters,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,sub_zero,hp]
    change (1/4)*(C*moment q (a+b+c))+(1/4)*(C*moment q (a-b-c))+
      (1/4)*(C*moment q (-a+b-c))+(1/4)*(C*moment q (-a-b+c))≤_
    linarith only [H]


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem permuteRows_zero (e : Fin 3 ≃ Fin 3) : permuteRows e 0=0 := rfl

private theorem permuteRows_succ (e : Fin 3 ≃ Fin 3) (j : Fin 3) :
    permuteRows e j.succ=(e j).succ := by simp [permuteRows]

private theorem row_center_zero (x : Fin 3 → ℝ) :
    signCenters (x 0) (x 1) (x 2) 0=∑ j,x j := by rw [Fin.sum_univ_three]; rfl

private theorem row_center_succ (x : Fin 3 → ℝ) (j : Fin 3) :
    signCenters (x 0) (x 1) (x 2) j.succ=2*x j-∑ k,x k := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · change x 0-x 1-x 2=2*x 0-(x 0+x 1+x 2)
    ring
  · change -x 0+x 1-x 2=2*x 1-(x 0+x 1+x 2)
    ring
  · change -x 0-x 1+x 2=2*x 2-(x 0+x 1+x 2)
    ring

private theorem permute_center (e : Fin 3 ≃ Fin 3) (x : Fin 3 → ℝ) (i : Fin 4) :
    signCenters ((x ∘ e) 0) ((x ∘ e) 1) ((x ∘ e) 2) i=
      signCenters (x 0) (x 1) (x 2) (permuteRows e i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [permuteRows_zero,row_center_zero,row_center_zero]
    exact e.sum_comp x
  · rw [permuteRows_succ,row_center_succ,row_center_succ]
    rw [show (∑ k,(x ∘ e) k)=∑ k,x k from e.sum_comp x]
    rfl

private theorem scalarBudget_permute {q k : ℝ} {w : Fin 4 → ℝ} (e : Fin 3 ≃ Fin 3)
    (H : ScalarBudget q (w ∘ permuteRows e) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hs,H⟩ := H
  refine ⟨a ∘ e.symm,fun j => ha _,?_,?_⟩
  · exact (e.symm.sum_comp a).trans_le hs
  · intro x
    obtain ⟨h,hH⟩ := H (x ∘ e)
    refine ⟨h,?_⟩
    simp_rw [permute_center] at hH
    have hleft := (permuteRows e).sum_comp fun j =>
      w j*moment q ((signCenters (x 0) (x 1) (x 2) j-h)/2)
    have hright := e.sum_comp fun j => a (e.symm j)*moment q (x j)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hH hright ⊢
    rwa [hleft,hright] at hH

private theorem sort_three (v : Fin 3 → ℝ) :
    ∃ e : Fin 3 ≃ Fin 3, v (e 2)≤v (e 1) ∧ v (e 1)≤v (e 0) := by
  have horder (u : Fin 3 ≃ Fin 3) (h : v (u 1)≤v (u 0)) :
      ∃ e : Fin 3 ≃ Fin 3, v (e 2)≤v (e 1) ∧ v (e 1)≤v (e 0) := by
    rcases le_or_gt (v (u 2)) (v (u 1)) with h21 | h21
    · exact ⟨u,h21,h⟩
    rcases le_or_gt (v (u 2)) (v (u 0)) with h20 | h20
    · refine ⟨(Equiv.swap 1 2).trans u,?_⟩
      change v (u 1)≤v (u 2) ∧ v (u 2)≤v (u 0)
      exact ⟨h21.le,h20⟩
    · refine ⟨((Equiv.swap 0 2).trans (Equiv.swap 0 1)).trans u,?_⟩
      change v (u 1)≤v (u 0) ∧ v (u 0)≤v (u 2)
      exact ⟨h,h20.le⟩
  rcases le_total (v 1) (v 0) with h | h
  · exact horder (Equiv.refl _) h
  · exact horder (Equiv.swap 0 1) h

/-- Every probability weight vector can be sorted by operations preserving the scalar budget. -/
private theorem scalarBudget_of_sorted {q k : ℝ}
    (hsorted : ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,w i≤1/2) →
      w 3≤w 2 → w 2≤w 1 → w 1≤w 0 → ScalarBudget q w k)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hs : (∑ i,w i)=1) (hb : ∀ i,w i≤1/2) :
    ScalarBudget q w k := by
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  let W := w ∘ walshEquiv i
  have hW : ∀ j,W j≤W 0 := by
    intro j
    change w (walshEquiv i j)≤w (walshEquiv i 0)
    rw [walsh_equiv_zero]
    exact hmax _ (Finset.mem_univ _)
  obtain ⟨e,he₁,he₂⟩ := sort_three (fun j => W j.succ)
  let V := W ∘ permuteRows e
  have hsum : (∑ j,V j)=1 :=
    ((permuteRows e).sum_comp W).trans (((walshEquiv i).sum_comp w).trans hs)
  apply scalarBudget_walsh i
  apply scalarBudget_permute e
  refine hsorted V (fun j => hw _) hsum (fun j => hb _) ?_ ?_ ?_
  · change W (permuteRows e (2 : Fin 3).succ)≤W (permuteRows e (1 : Fin 3).succ)
    simpa only [permuteRows_succ] using he₁
  · change W (permuteRows e (1 : Fin 3).succ)≤W (permuteRows e (0 : Fin 3).succ)
    simpa only [permuteRows_succ] using he₂
  · change W (permuteRows e 1)≤W (permuteRows e 0)
    rw [permuteRows_zero]
    exact hW _


@[simp] private theorem tailPermutation_zero (e : Equiv.Perm (Fin 3)) : tailPermutation e 0 = 0 :=
  permuteRows_zero e

@[simp] private theorem tailPermutation_succ (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    tailPermutation e i.succ = (e i).succ :=
  permuteRows_succ e i

/-- A residual closed under permutations of the light rows can be proved on
the ordered light chamber with the same row zero and scalar cap. -/
private theorem scalarBudget_of_tail_sorted {q k : ℝ} {w : Fin 4 → ℝ}
    {residual : (Fin 4 → ℝ) → Prop} (hw : residual w)
    (transport : ∀ e : Equiv.Perm (Fin 3), residual w → residual (w ∘ tailPermutation e))
    (sorted : ∀ v : Fin 4 → ℝ, residual v → v 3 ≤ v 2 → v 2 ≤ v 1 → ScalarBudget q v k) :
    ScalarBudget q w k := by
  obtain ⟨e,h32,h21⟩ := sort_three (fun i => w i.succ)
  apply scalarBudget_permute e
  refine sorted (w ∘ tailPermutation e) (transport e hw) ?_ ?_
  · change w (tailPermutation e (2 : Fin 3).succ) ≤ w (tailPermutation e (1 : Fin 3).succ)
    simpa only [tailPermutation_succ] using h32
  · change w (tailPermutation e (1 : Fin 3).succ) ≤ w (tailPermutation e (0 : Fin 3).succ)
    simpa only [tailPermutation_succ] using h21


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false


private theorem criticalP_gt_one : 1<criticalP := by
  have h : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have H := Real.strictMonoOn_log (show (3/2:ℝ)∈Set.Ioi 0 by norm_num)
    (show (3:ℝ)∈Set.Ioi 0 by norm_num) (show (3/2:ℝ)<3 by norm_num)
  exact (lt_div_iff₀ h).mpr (by simpa using H)

private theorem critical_holder_conjugate : criticalP.HolderConjugate criticalQ := by
  have hlog : Real.log (3/2)=Real.log 3-Real.log 2 := by rw [Real.log_div (by norm_num) (by norm_num)]
  have h2 := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have h3 := (Real.log_pos (show (1:ℝ)<3 by norm_num)).ne'
  have h32 := (Real.log_pos (show (1:ℝ)<3/2 by norm_num)).ne'
  have H := Real.HolderConjugate.conjExponent criticalP_gt_one
  have h : criticalP/(criticalP-1)=criticalQ := by
    have hn : criticalP-1≠0 := sub_ne_zero.mpr criticalP_gt_one.ne'
    rw [div_eq_iff hn]
    unfold criticalP criticalQ
    field_simp [h2,h3,h32]
    rw [hlog]
    ring
  simpa only [Real.conjExponent,h] using H

private theorem criticalQ_le_two : criticalQ≤2 := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have H := Real.log_le_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)≤4 by norm_num)
  have J := Real.log_pow (2:ℝ) 2
  norm_num at J
  exact (div_le_iff₀ h2).mpr (by linarith only [H,J])

private theorem criticalQ_uniform_scale : 3*(1/2:ℝ)^criticalQ=1 := by
  have h2 := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have H : (2:ℝ)^criticalQ=3 := by
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h2],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),H]
  norm_num

private theorem critical_budget_of_sorted_interior
    (budget : ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → ScalarBudget criticalQ w 1) :
    ∀ w : Fin 4 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,w i≤1/2) → ScalarBudget criticalQ w 1 := by
  apply scalarBudget_of_sorted
  intro w hw hs hb h₃ h₂ h₁
  have hq := critical_holder_conjugate.symm.lt
  by_cases hz : w 3=0
  · exact scalarBudget_at_boundary hq.le hw hs (Or.inl hz)
  by_cases hh : w 0=1/2
  · exact scalarBudget_at_boundary hq.le hw hs (Or.inr hh)
  have h₂₀ := h₂.trans h₁
  have h₃₀ := h₃.trans h₂₀
  have hs' := hs
  rw [Fin.sum_univ_four] at hs'
  have hW : 1/4≤w 0 := by linarith only [hs',h₁,h₂₀,h₃₀]
  rcases hW.eq_or_lt with hU | hU
  · have h₁' : w 1=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have h₂' : w 2=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have h₃' : w 3=1/4 := by linarith only [hs',h₁,h₂₀,h₃₀,hU]
    have he : w=(fun _ => 1/4) := by
      funext j
      fin_cases j
      · exact hU.symm
      · exact h₁'
      · exact h₂'
      · exact h₃'
    rw [he]
    exact scalarBudget_uniform (zero_lt_one.trans hq).le criticalQ_le_two criticalQ_uniform_scale.le
  · exact budget w hs (lt_of_le_of_ne (hw 3) (fun e => hz e.symm)) h₃ h₂ h₁ hU
      (lt_of_le_of_ne (hb 0) hh)

/-- Ordinary Hlawka on the entire lower interval follows from one endpoint scalar budget. -/
private theorem lower_interval_of_sorted_endpoint_budgets
    (budget : ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → ScalarBudget criticalQ w 1) :
    ∀ p : ℝ, 2≤p → p≤Real.log 3/Real.log (3/2) → ∀ n : ℕ,
      HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) 1 := by
  intro p hp hpW n
  apply lp_Hlawka_of_ge (p:=criticalP) (by linarith only [hp]) hpW
  intro x y z
  have H := ordinary_hlawka_of_scalar_budgets critical_holder_conjugate
    (critical_budget_of_sorted_interior budget) x y z
  rw [hlawkaDeficit_eq] at H
  linarith only [H]


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false


private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

private theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

private theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)


private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

private theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]


private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)

private theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000





private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

private theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩








private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]





private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)





private theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

private theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht



private theorem RayTrial.translation_of_linearCenter {trial : RayTrial} {r : RayRectangle} {main : Fin 3}
    {h : Fin 3 → ℚ} (fixed : trial.UsesLinearCenter r main h) (x y : ℝ) :
    trial.translation r x y = ∑ j, (h j : ℝ) * rayPoint main x y j := by
  rcases fixed with ⟨hc, hx, hy⟩
  rw [RayTrial.translation, hc, hx, hy]
  push_cast
  fin_cases main <;> simp [Fin.sum_univ_three, rayPoint, horizontalRay, verticalRay] <;> ring



private theorem RayTree.sound_with_linearCenter {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} {h : Fin 3 → ℚ} (H : tree.Valid r main lo hi profiles)
    (fixed : tree.UsesLinearCenter r main h) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (∑ j, (h j:ℝ) * rayPoint main x y j)) := by
  induction tree generalizing r with
  | leaf data =>
    change data.trial.UsesLinearCenter r main h at fixed
    rw [← RayTrial.translation_of_linearCenter fixed x y]
    exact RayLeaf.sound H hlo hl hh hx hy
  | split axis lower upper left right =>
    obtain ⟨side, hs, ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 fixed.1 hs ht
    · exact right H.2 fixed.2 hs ht

private theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

private theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false






end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false



private theorem RatInterval.contains_natPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0≤I.lo) (n : ℕ) : (I.natPower n).Contains (x^n) := by
  unfold RatInterval.Contains RatInterval.natPower
  push_cast
  have hp' : (0:ℝ)≤I.lo := by exact_mod_cast hp
  exact ⟨pow_le_pow_left₀ hp' h.1 _,pow_le_pow_left₀ (hp'.trans h.1) h.2 _⟩

private theorem RatInterval.contains_intPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0<I.lo) (k : ℤ) : (I.intPower k).Contains (x^k) := by
  cases k with
  | ofNat n => simpa [RatInterval.intPower] using RatInterval.contains_natPower h hp.le n
  | negSucc n =>
    have hInv := RatInterval.contains_reciprocal (RatInterval.contains_natPower h hp.le (n+1))
      (show 0<(I.natPower (n+1)).lo from pow_pos hp _)
    simpa [RatInterval.intPower,zpow_negSucc,one_div] using hInv













private theorem powerGridPoint_mem {n : ℕ} (hn : 0<n) (i : Fin (n+1)) :
    ((powerGridPoint n i:ℚ):ℝ)∈Icc (1:ℝ) 2 := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hi : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi₀ : (0:ℝ)≤(i.val:ℝ) := Nat.cast_nonneg _
  unfold powerGridPoint
  push_cast
  exact ⟨by linarith only [div_nonneg hi₀ hN.le],by linarith only [(div_le_one hN).mpr hi]⟩

private theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num

private theorem MantissaCell.secant_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.secant grid).Contains ((c.mantissa:ℝ)^q) := by
  have cq : (0:ℝ)<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hR : ((c.right:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.succ
  have hPos : c.left<c.right := by
    have hN : (0:ℚ)<n := by exact_mod_cast hn
    unfold MantissaCell.left MantissaCell.right powerGridPoint
    apply add_lt_add_right
    apply div_lt_div_of_pos_right _ hN
    exact_mod_cast Nat.lt_succ_self c.index.val
  have hΔ : 0<c.right-c.left := sub_pos.mpr hPos
  have hθ₀ : 0≤c.fraction := div_nonneg (sub_nonneg.mpr hc.2.2) hΔ.le
  have hθ₁ : c.fraction≤1 := (div_le_one hΔ).mpr (sub_le_sub_left hc.2.1 _)
  have hf : c.fraction*c.left+(1-c.fraction)*c.right=c.mantissa := by
    unfold MantissaCell.fraction
    field_simp [hΔ.ne']
    ring
  have hh := rpow_secant_mantissa (θ:=(c.fraction:ℝ)) cq.le hq₃ hL hR
    (by exact_mod_cast hθ₀) (by exact_mod_cast hθ₁)
  have hEq : (c.fraction:ℝ)*(c.left:ℝ)+(1-(c.fraction:ℝ))*(c.right:ℝ)=(c.mantissa:ℝ) := by exact_mod_cast hf
  dsimp only at hh
  rw [hEq] at hh
  have eL := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hlo hql hqh
  have eR := PowerIntervalCertificate.sound (hg.1 c.index.succ) hlo hql hqh
  have hLR := RatInterval.contains_add (RatInterval.contains_scale eL c.fraction)
    (RatInterval.contains_scale eR (1-c.fraction))
  simp only [Rat.cast_sub,Rat.cast_one] at hLR
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  unfold MantissaCell.secant RatInterval.Contains
  push_cast
  refine ⟨max_le (Real.rpow_nonneg hm _)
    ((sub_le_sub_right hLR.1 _).trans hh.1),?_⟩
  exact hh.2.trans (add_le_add hLR.2 (le_refl _))

private theorem MantissaCell.sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.range grid).Contains ((x:ℝ)^q) := by
  have hS := MantissaCell.secant_sound c hc hg hn hlo hql hqh hq₃
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  have e₂ := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hlo hql hqh
  rw [PowerGrid.last_is_two hn] at e₂
  have hTwo := RatInterval.contains_intPower e₂ hg.2 c.base.shift
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hPow : ((2:ℝ)^c.base.shift)^q=((2:ℝ)^q)^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_intCast]
  rw [hx,Real.mul_rpow hm (zpow_nonneg (by norm_num) _),hPow]
  exact RatInterval.contains_mul hS hTwo




private theorem PowerGrid.pointRange_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hc : PowerGrid.CheckPoint n hn x) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.pointRange hn x).Contains ((x:ℝ)^q) := by
  unfold PowerGrid.pointRange
  split_ifs with h
  · have hq : 0<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
    rw [h,Rat.cast_zero,Real.zero_rpow hq.ne']
    simpa using RatInterval.point_contains 0
  · exact (mantissaCell n hn x).sound (hc.resolve_left h) hg hn hlo hql hqh hq₃


private theorem PowerGrid.intervalRange_sound {n : ℕ} {x : RatInterval} {lo hi : ℚ} {q y : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hx : 0≤x.lo) (hy : x.Contains y) (hl : PowerGrid.CheckPoint n hn x.lo)
    (hr : PowerGrid.CheckPoint n hn x.hi) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.intervalRange hn x).Contains (y^q) := by
  have hq : 0≤q := (show (0:ℝ)≤lo by exact_mod_cast hlo.le).trans hql
  have hx' : (0:ℝ)≤x.lo := by exact_mod_cast hx
  have eL := PowerGrid.pointRange_sound (grid:=grid) hn hl hg hlo hql hqh hq₃
  have eR := PowerGrid.pointRange_sound (grid:=grid) hn hr hg hlo hql hqh hq₃
  exact ⟨eL.1.trans (Real.rpow_le_rpow hx' hy.1 hq),
    (Real.rpow_le_rpow (hx'.trans hy.1) hy.2 hq).trans eR.2⟩


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem signedMoment_sub_bound {q x y : ℝ} (hq : 1<q) (hq' : q≤2) (hxy : x≤y) :
    signedMoment q y-signedMoment q x≤2^(2-q)*(y-x)^(q-1) := by
  have hs : 0≤q-1 := sub_nonneg.mpr hq.le
  have hs' : q-1≤1 := by linarith only [hq']
  have hxyn : 0≤y-x := sub_nonneg.mpr hxy
  have hC : (1:ℝ)≤(2:ℝ)^(2-q) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')
  have hconst : (y-x)^(q-1)≤(2:ℝ)^(2-q)*(y-x)^(q-1) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hxyn _) hC
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
    have H := Real.rpow_add_le_add_rpow hxyn hx hs hs'
    rw [sub_add_cancel] at H
    exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using H)).trans hconst
  by_cases hy : 0≤y
  · rw [if_neg hx,if_pos hy,sub_neg_eq_add]
    have huv : 0≤-x := neg_nonneg.mpr (le_of_not_ge hx)
    have hhalf : (0:ℝ)≤1/2 := by norm_num
    have hJ := (Real.concaveOn_rpow hs hs').2
      (show y∈Ici 0 from hy) (show -x∈Ici 0 from huv)
      hhalf hhalf (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hJ
    rw [show (1/2:ℝ)*y+1/2 * -x=(y-x)/2 by ring,
      Real.div_rpow hxyn (by norm_num)] at hJ
    have H : (2:ℝ)/2^(q-1)=2^(2-q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ ≤ 2*((y-x)^(q-1)/2^(q-1)) := by linarith only [hJ]
      _ = _ := by rw [←H]; ring
  · rw [if_neg hx,if_neg hy,sub_neg_eq_add]
    have hyn : 0≤-y := neg_nonneg.mpr (le_of_not_ge hy)
    have H := Real.rpow_add_le_add_rpow hxyn hyn hs hs'
    rw [show y-x+ -y= -x by ring] at H
    exact (by linarith only [H] : -(-y)^(q-1)+(-x)^(q-1)≤(y-x)^(q-1)).trans hconst

/-- Sharp uniform Jensen-gap bound for powers between one and two. -/
private theorem moment_jensen_gap {q a b θ : ℝ} (hq : 1<q) (hq' : q≤2)
    (hθ : 0≤θ) (hθ' : θ≤1) (hab : a≤b) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)
      ≤ 4*θ*(1-θ)*moment q ((b-a)/2) := by
  let L := b-a
  let m := θ*a+(1-θ)*b
  let C := θ*(1-θ)*2^(2-q)*L^q
  let f := fun t : ℝ =>
    C*t^q-θ*moment q (m-(1-θ)*L*t)-(1-θ)*moment q (m+θ*L*t)+moment q m
  have hL : 0≤L := sub_nonneg.mpr hab
  have hW : 0≤1-θ := sub_nonneg.mpr hθ'
  have hd (t : ℝ) :
      HasDerivAt f (C*(q*t^(q-1))-θ*(1-θ)*L*q*
        (signedMoment q (m+θ*L*t)-signedMoment q (m-(1-θ)*L*t))) t := by
    have h₁ : HasDerivAt (fun s : ℝ => m-(1-θ)*L*s) (-(1-θ)*L) t := by
      have H := (((hasDerivAt_id t).const_mul ((1-θ)*L)).neg).const_add m
      simpa only [id_eq,Pi.neg_apply,mul_one,sub_eq_add_neg,neg_mul] using H
    have h₂ : HasDerivAt (fun s : ℝ => m+θ*L*s) (θ*L) t := by
      simpa only [id_eq,one_mul,mul_one,add_comm] using
        (((hasDerivAt_id t).const_mul (θ*L)).add_const m)
    have hR := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hA := ((hasDerivAt_moment hq _).comp t h₁).const_mul θ
    have hB := ((hasDerivAt_moment hq _).comp t h₂).const_mul (1-θ)
    convert ((hR.sub hA).sub hB).add_const (moment q m) using 1 <;>
      first | rfl | ring
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0≤t := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have E : (m+θ*L*t)-(m-(1-θ)*L*t)=L*t := by ring
    have horder := sub_nonneg.mp (E.symm ▸ mul_nonneg hL ht')
    have H := signedMoment_sub_bound hq hq' horder
    rw [E,Real.mul_rpow hL ht'] at H
    have hfactor : 0≤θ*(1-θ)*L*q :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ hW) hL) (by linarith only [hq])
    have hPow : L*L^(q-1)=L^q := by
      by_cases hz : L=0
      · simp [hz,Real.zero_rpow (by linarith only [hq] : q≠0)]
      · rw [mul_comm,← Real.rpow_add_one hz]
        congr 1
        ring
    rw [(hd t).deriv]
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left H hfactor).trans_eq ?_)
    dsimp [C]
    calc
      _ = θ*(1-θ)*2^(2-q)*q*(L*L^(q-1))*t^(q-1) := by ring
      _ = _ := by rw [hPow]; ring
  have H := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have h0 : f 0=0 := by
    simp [f,Real.zero_rpow (by linarith only [hq] : q≠0)]
    ring
  have ha : m-(1-θ)*L=a := by dsimp [m,L]; ring
  have hb : m+θ*L=b := by dsimp [m,L]; ring
  have HC : C=4*θ*(1-θ)*moment q (L/2) := by
    dsimp only [C]
    rw [moment,abs_of_nonneg (div_nonneg hL (by norm_num)),Real.div_rpow hL (by norm_num),
      Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num]
    ring
  rw [h0] at H
  simp only [f,Real.one_rpow,mul_one,ha,hb] at H
  rw [← show L=b-a from rfl,←HC]
  linarith only [H]


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem signedMoment_sub_lower {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : -B≤x) (hy : y≤B) (hxy : x≤y) :
    (q-1)*B^(q-2)*(y-x)≤signedMoment q y-signedMoment q x := by
  let C := (q-1)*B^(q-2)
  have hpositive {s t : ℝ} (hs : 0≤s) (ht : t≤B) (hst : s≤t) :
      C*(t-s)≤t^(q-1)-s^(q-1) := by
    have mono : MonotoneOn (fun z : ℝ => z^(q-1)-C*z) (Icc 0 B) := by
      have hD (z : ℝ) (hz : 0<z) :
          HasDerivAt (fun z : ℝ => z^(q-1)-C*z) ((q-1)*z^(q-2)-C) z := by
        have H := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne')).sub
          ((hasDerivAt_id z).const_mul C)
        convert H using 1 <;> first | rfl |
          simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
      refine monotoneOn_of_deriv_nonneg (f:=fun z : ℝ => z^(q-1)-C*z)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        exact (hD z hz.1).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hD z hz.1).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hq₂))
          (sub_nonneg.mpr hq.le))
    have H := mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
    change s^(q-1)-C*s≤t^(q-1)-C*t at H
    linarith only [H]
  unfold signedMoment
  by_cases hx₀ : 0≤x
  · rw [if_pos hx₀,if_pos (hx₀.trans hxy)]
    exact hpositive hx₀ hy hxy
  · by_cases hy₀ : 0≤y
    · rw [if_neg hx₀,if_pos hy₀,sub_neg_eq_add]
      have H := hpositive (s:=0) le_rfl hy hy₀
      have G := hpositive (s:=0) le_rfl (neg_le.mp hx) (neg_nonneg.mpr (le_of_not_ge hx₀))
      rw [Real.zero_rpow (sub_ne_zero.mpr hq.ne')] at H G
      linarith only [H,G]
    · rw [if_neg hx₀,if_neg hy₀,sub_neg_eq_add]
      have H := hpositive (neg_nonneg.mpr (le_of_not_ge hy₀)) (neg_le.mp hx) (neg_le_neg hxy)
      linarith only [H]

/-- The sum of two power moments gains the quadratic Jensen gap on a bounded interval. -/
private theorem moment_jensen_gap_lower {q B a b θ : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (ha : |a|≤B) (hb : |b|≤B) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2≤
      θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => moment q x-C*x^2
  have hd (x : ℝ) : HasDerivAt f (q*signedMoment q x-(2*C)*x) x := by
    have H := (hasDerivAt_moment hq x).sub (((hasDerivAt_id x).pow 2).const_mul C)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Icc (-B) B)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv,(hd y).deriv]
    have H := signedMoment_sub_lower hq hq₂ hB (interior_subset hx).1 (interior_subset hy).2 hxy
    have H' := mul_le_mul_of_nonneg_left H (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H']
  have HF := H.convexOn_of_deriv (convex_Icc (-B) B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 (abs_le.mp ha) (abs_le.mp hb) hθ (sub_nonneg.mpr hθ₁)
    (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change C*θ*(1-θ)*(b-a)^2≤_
  linarith only [HH,E]

private theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]

private theorem moment_jensen_gap_upper_of_positive {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B) (ha : B≤a) (hb : B≤b)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => C*x^2-moment q x
  have hd (x : ℝ) : HasDerivAt f ((2*C)*x-q*signedMoment q x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul C).sub (hasDerivAt_moment hq x)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Ici B)) := by
    intro x hx y hy hxy
    have h₀ : B≤x := interior_subset hx
    have h₁ : B≤y := interior_subset hy
    simp only [(hd x).deriv,(hd y).deriv,signedMoment,if_pos (hB.le.trans h₀),if_pos (hB.le.trans h₁)]
    have H := mul_le_mul_of_nonneg_left (rpow_sub_upper hq hq₂ hB h₀ hxy) (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H]
  have HF := H.convexOn_of_deriv (convex_Ici B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 ha hb hθ (sub_nonneg.mpr hθ₁) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change _≤C*θ*(1-θ)*(b-a)^2
  linarith only [HH,E]

private theorem moment_jensen_gap_upper_of_separation {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B))
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact moment_jensen_gap_upper_of_positive hq hq₂ hB ha hb hθ hθ₁
  · have H := moment_jensen_gap_upper_of_positive hq hq₂ hB (le_neg.mp ha) (le_neg.mp hb) hθ hθ₁
    have E : θ* -a+(1-θ)* -b= -(θ*a+(1-θ)*b) := by ring
    have G : (-b - -a)^2=(b-a)^2 := by ring
    simpa only [E,G,moment,abs_neg] using H


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false







private theorem edge_budget_gap (q ε σ η a t d : ℝ) :
    edgeScore q ε σ η a t d (η*d)-edgeBudgetValue q ε σ η a t d=
      edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d := by
  have HA : edgeMix η*(a-d+η*d)+(1-edgeMix η)*(a+d+η*d)=a := by
    unfold edgeMix
    ring
  have HB : edgeMix η*(t-d)+(1-edgeMix η)*(t+d)=t-η*d := by
    unfold edgeMix
    ring
  have HC : (1-edgeMix η)*(t-d)+(1-(1-edgeMix η))*(t+d)=t+η*d := by
    unfold edgeMix
    ring
  simp only [edgeScore,edgeBudgetValue,edgeSmallGap,edgeLargeGap,edgeGap,HA,HB,HC]
  unfold edgeMix
  ring

private theorem edge_smallGap_upper {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) :
    edgeSmallGap q ε η a d≤ε*(1-η^2)*moment q d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have h₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have h₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have H := moment_jensen_gap hq hq₂ h₀ h₁
    (show a-d+η*d≤a+d+η*d by linarith only [hd])
  have E : ((a+d+η*d)-(a-d+η*d))/2=d := by ring
  rw [E] at H
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

private theorem edge_largeGap_lower {q ε σ η t d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε)
    (hη : |η|≤1) (ht : 0≤t) (hd : 0≤d) (hB : 0<t+d) :
    q*(q-1)/2*(t+d)^(q-2)*(1-ε)*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have ha : |t-d|≤t+d := by
    exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hd]⟩
  have hb : |t+d|≤t+d := by rw [abs_of_pos hB]
  have H := moment_jensen_gap_lower hq hq₂ hB ha hb hθ₀ hθ₁
  have G := moment_jensen_gap_lower hq hq₂ hB ha hb
    (sub_nonneg.mpr hθ₁) (by linarith only [hθ₀] : 1-edgeMix η≤1)
  have L := mul_le_mul_of_nonneg_left H (div_nonneg h₀ (by norm_num : (0:ℝ)≤2))
  have R := mul_le_mul_of_nonneg_left G (div_nonneg h₁ (by norm_num : (0:ℝ)≤2))
  unfold edgeLargeGap edgeGap
  refine le_trans ?_ (add_le_add L R)
  unfold edgeMix
  ring_nf
  exact le_rfl


end HlawkaSchatten.Threshold

end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem signedMoment_abs_sub_bound {q x y : ℝ} (hq : 1<q) (h₂ : q≤2) :
    |signedMoment q y-signedMoment q x|≤2^(2-q)*|y-x|^(q-1) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h

private theorem multiply_power_sub_one {x q : ℝ} (_hx : 0≤x) (hq : 0<q) :
    x*x^(q-1)=x^q := by
  by_cases h0 : x=0
  · simp [h0,Real.zero_rpow hq.ne']
  · rw [mul_comm,← Real.rpow_add_one h0]
    congr 1
    ring

private theorem moment_taylor_upper {q : ℝ} (hq : 1<q) (h₂ : q≤2) (x d : ℝ) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+2^(2-q)*moment q d := by
  let C := 2^(2-q)*moment q d
  let f := fun t : ℝ => (moment q x+q*signedMoment q x*d*t+C*t^q)-moment q (x+d*t)
  have hder (t : ℝ) :
      HasDerivAt f (C*q*t^(q-1)-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have hA := ((hasDerivAt_id t).const_mul (q*signedMoment q x*d)).const_add (moment q x)
    have hB := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hD : HasDerivAt (fun s : ℝ => x+d*s) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have hE := (hasDerivAt_moment hq _).comp t hD
    convert (hA.add hB).sub hE using 1 <;> first | rfl | ring
  have hf : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht₀ := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have hq₀ : 0<q := zero_lt_one.trans hq
    let g := signedMoment q (x+d*t)-signedMoment q x
    have H : |g|≤2^(2-q)*(|d|^(q-1)*t^(q-1)) := by
      have H := signedMoment_abs_sub_bound (x:=x) (y:=x+d*t) hq h₂
      simpa only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀,
        Real.mul_rpow (abs_nonneg d) ht₀] using H
    have HH : q*d*g≤C*q*t^(q-1) := by
      calc
        q*d*g = q*(d*g) := by ring
        _ ≤ q*(|d| * |g|) := mul_le_mul_of_nonneg_left
          (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (2^(2-q)*(|d|^(q-1)*t^(q-1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = C*q*t^(q-1) := by
          dsimp [C,moment]
          calc
            _ = ((2:ℝ)^(2-q))*(|d| * |d|^(q-1))*q*t^(q-1) := by ring
            _ = _ := by rw [multiply_power_sub_one (abs_nonneg d) hq₀]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr HH
  have H := hf (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  simpa only [f,Real.zero_rpow (by linarith only [hq] : q≠0),mul_zero,add_zero,sub_self,
    Real.one_rpow,mul_one,sub_nonneg] using H

/-- A weighted collection of translated moments gains a power of its center gradient. -/
private theorem weighted_moment_descent {ι : Type*} [Fintype ι] {q A : ℝ}
    (hq : 1<q) (h₂ : q≤2) (hA : 2^(2-q)≤A)
    (w x u : ι → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hu : ∀ i,|u i|=1) :
    let g := ∑ i,w i*u i*signedMoment q (x i)
    ∃ s : ℝ, (∑ i,w i*moment q (x i+u i*s))≤
      (∑ i,w i*moment q (x i))-(q-1)*(|g|^(q/(q-1))/A^(1/(q-1))) := by
  intro g
  let R : ℝ := 1/(q-1)
  let b := (|g|/A)^R
  let s := if 0≤g then -b else b
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hR : R*(q-1)=1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hb : 0≤b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA₀.le) _
  have hB : b^(q-1)=|g|/A := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hA₀.le),hR,Real.rpow_one]
  have hp : 0<q := zero_lt_one.trans hq
  have hP : A*b^q=|g| * b := by
    rw [← multiply_power_sub_one hb hp,hB]
    field_simp [hA₀.ne']
  have hS : |s|=b := by
    dsimp only [s]
    split <;> simp [abs_of_nonneg hb]
  have hGs : g*s= -(|g| * b) := by
    dsimp only [s]
    split
    · rw [abs_of_nonneg ‹0≤g›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹¬0≤g›)]; ring
  have hExp : R+1=q/(q-1) := by
    dsimp [R]
    field_simp [sub_ne_zero.mpr hq.ne']
    <;> ring
  have hGain : |g| * b=|g|^(q/(q-1))/A^R := by
    dsimp only [b]
    rw [Real.div_rpow (abs_nonneg _) hA₀.le,←mul_div_assoc,←hExp,mul_comm |g|]
    by_cases hg : g=0
    · have hr : 0<R+1 := by dsimp [R]; positivity
      simp [hg,Real.zero_rpow hr.ne']
    · rw [Real.rpow_add_one (abs_ne_zero.mpr hg)]
  refine ⟨s,?_⟩
  have upper (i : ι) :
      moment q (x i+u i*s)≤moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q := by
    have H := moment_taylor_upper hq h₂ (x i) (u i*s)
    have hpw : moment q (u i*s)=b^q := by rw [moment,abs_mul,hu i,one_mul,hS]
    rw [hpw] at H
    have hPow := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hb q)
    linarith only [H,hPow,show q * signedMoment q (x i) * (u i*s)=q*s*(u i*signedMoment q (x i)) by ring]
  calc
    _ ≤ ∑ i,w i*(moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
    _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h (i : ι) : w i*(q*s*(u i*signedMoment q (x i)))=q*s*(w i*u i*signedMoment q (x i)) := by ring
      simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      change _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q
      ring
    _ = _ := by
      rw [hGs,hP,← hGain]
      ring


end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec_four_two {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2=c := rfl
private theorem vec_four_three {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3=d := rfl


private theorem edge_score_descent {q C ε σ η a t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hC : 2^(2-q)≤C) (hE : 0≤ε) (hη : |η|≤1)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) :
    ∃ s', edgeScore q ε σ η a t d s'≤edgeScore q ε σ η a t d s-
      (q-1)*(|edgeGradient q ε σ η a t d s|^(q/(q-1))/C^(1/(q-1))) := by
  let w : Fin 4 → ℝ :=
    ![(1-ε+σ*ε)/2,(1-ε-σ*ε)/2,ε*edgeMix η,ε*(1-edgeMix η)]
  let x : Fin 4 → ℝ := ![t-s,t+s,a-d+s,a+d+s]
  let u : Fin 4 → ℝ := ![-1,1,1,1]
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hW : ∀ i,0≤w i := by
    intro i
    fin_cases i
    · exact div_nonneg h₀ (by norm_num)
    · exact div_nonneg h₁ (by norm_num)
    · exact mul_nonneg hE hθ₀
    · exact mul_nonneg hE (sub_nonneg.mpr hθ₁)
  have hSum : ∑ i,w i=1 := by
    simp only [w,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three]
    ring
  have hU : ∀ i,|u i|=1 := by
    intro i
    fin_cases i <;> norm_num [u,Matrix.cons_val_two,Matrix.cons_val_three]
  obtain ⟨z,H⟩ := weighted_moment_descent hq hq₂ hC w x u hW hSum hU
  have E (z : ℝ) :
      (∑ i,w i*moment q (x i+u i*z))=edgeScore q ε σ η a t d (s+z) := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeScore,one_mul,neg_one_mul]
    have e₀ : t-s + -z=t-(s+z) := by ring
    rw [e₀]
    simp only [add_assoc]
  have hG : (∑ i,w i*u i*signedMoment q (x i))=edgeGradient q ε σ η a t d s := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeGradient]
    ring
  have E0 : (∑ i,w i*moment q (x i))=edgeScore q ε σ η a t d s := by
    simpa only [mul_zero,add_zero] using E 0
  refine ⟨s+z,?_⟩
  rw [←E z,←E0,←hG]
  exact H

private theorem edge_smallGap_smooth {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) (hA : 0 < |a|-2*d) :
    edgeSmallGap q ε η a d≤ε*(q*(q-1)/2)*(|a|-2*d)^(q-2)*(1-η^2)*d^2 := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hu := mul_le_mul_of_nonneg_right hm hd
  have hv := mul_le_mul_of_nonneg_right hM hd
  have Hsign :
      (|a|-2*d≤a-d+η*d ∧ |a|-2*d≤a+d+η*d) ∨
        (a-d+η*d≤ -(|a|-2*d) ∧ a+d+η*d≤ -(|a|-2*d)) := by
    rcases le_total 0 a with H | H
    · left
      rw [abs_of_nonneg H]
      constructor <;> linarith only [hd,hu,hv]
    · right
      rw [abs_of_nonpos H]
      constructor <;> linarith only [hd,hu,hv]
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hA Hsign hθ₀ hθ₁
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

private theorem abs_signedMoment {q x : ℝ} : |signedMoment q x|=|x|^(q-1) := by
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,abs_of_nonneg (Real.rpow_nonneg hx _),abs_of_nonneg hx]
  · have H : x<0 := lt_of_not_ge hx
    rw [if_neg hx,abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr H.le) _),abs_of_neg H]


end HlawkaSchatten.Threshold

end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring


private theorem largeShift_abs_power {q a b t s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) :
    |largeShift q a b t s|≤|s|^(q-1) := by
  have positive {a b s : ℝ} (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) (hs : 0≤s) :
      |largeShift q a b t s|≤s^(q-1) := by
    have A := signedMoment_mono hq.le (show t-s≤t by linarith only [hs])
    have B := signedMoment_mono hq.le (show t≤t+s by linarith only [hs])
    have h := add_nonneg (mul_nonneg ha (sub_nonneg.mpr A)) (mul_nonneg hb (sub_nonneg.mpr B))
    unfold largeShift
    rw [abs_of_nonneg h]
    have H := add_le_add (mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr A))
      (mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr B))
    have G := mul_le_mul_of_nonneg_left (signedMoment_sub_bound hq hq₂
      (show t-s≤t+s by linarith only [hs])) (by norm_num : (0:ℝ)≤1/2)
    have E : (1/2:ℝ)*((2:ℝ)^(2-q)*(t+s-(t-s))^(q-1))=s^(q-1) := by
      rw [show t+s-(t-s)=2*s by ring,Real.mul_rpow (by norm_num) hs]
      have hpow : (2:ℝ)^(2-q)*2^(q-1)=2 := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),show (2-q)+(q-1)=1 by ring,
          Real.rpow_one]
      calc
        _ = (1/2:ℝ)*(2^(2-q)*2^(q-1))*s^(q-1) := by ring
        _ = _ := by rw [hpow]; ring
    rw [E] at G
    linarith only [H,G]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact positive ha hb ha' hb' hs
  · have E : largeShift q b a t (-s)= -(largeShift q a b t s) := by
      unfold largeShift
      rw [sub_neg_eq_add,show t+ -s=t-s by ring]
      ring
    rw [abs_of_nonpos hs]
    simpa only [E,abs_neg] using positive hb ha hb' ha' (neg_nonneg.mpr hs)

private theorem largeShift_abs_smooth {q a b t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (hSum : a+b≤1) (hd : |s|≤d) (hT : 0<t-d) :
    |largeShift q a b t s|≤(q-1)*(t-d)^(q-2)*d := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have h0 : t-d≤t := by linarith only [hd₀]
  have h1 : t-d≤t-s := by linarith only [hhi]
  have h2 : t-d≤t+s := by linarith only [hlo]
  have H := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h1,h0⟩)
  have G := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h0,h2⟩)
  rw [show t-(t-s)=s by ring] at H
  rw [add_sub_cancel_left] at G
  let C := (q-1)*(t-d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hT.le _)
  unfold largeShift
  calc
    _ ≤ a * |signedMoment q t-signedMoment q (t-s)| +
          b * |signedMoment q (t+s)-signedMoment q t| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le
        (a*(signedMoment q t-signedMoment q (t-s))) (b*(signedMoment q (t+s)-signedMoment q t))
    _ ≤ a*(C * |s|)+b*(C * |s|) :=
      add_le_add (mul_le_mul_of_nonneg_left H ha) (mul_le_mul_of_nonneg_left G hb)
    _ = C*((a+b) * |s|) := by ring
    _ ≤ C*d := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hSum).trans hd) hC


private theorem smallPair_abs_arguments {a d s : ℝ} (hd : |s|≤d) :
    |a-d+s|≤|a|+2*d ∧ |a+d+s|≤|a|+2*d := by
  have hd₀ := (abs_nonneg s).trans hd
  have hminus : |a-d|≤|a|+d := by
    simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg hd₀] using abs_add_le a (-d)
  have hplus : |a+d|≤|a|+d := by simpa only [abs_of_nonneg hd₀] using abs_add_le a d
  constructor
  · exact (abs_add_le (a-d) s).trans (by linarith only [hminus,hd])
  · exact (abs_add_le (a+d) s).trans (by linarith only [hplus,hd])

private theorem weighted_pair_abs_le {a b x y C : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : |x|≤C) (hy : |y|≤C) : |a*x+b*y|≤(a+b)*C := by
  calc
    _ ≤ a * |x| + b * |y| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
    _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

private theorem smallPairGradient_abs {q e θ a d s : ℝ} (hq : 1<q)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) :
    |smallPairGradient q e θ a d s|≤e*(|a|+2*d)^(q-1) := by
  obtain ⟨hm,hp⟩ := smallPair_abs_arguments (a:=a) hd
  have A := Real.rpow_le_rpow (abs_nonneg (a-d+s)) hm (sub_nonneg.mpr hq.le)
  have B := Real.rpow_le_rpow (abs_nonneg (a+d+s)) hp (sub_nonneg.mpr hq.le)
  rw [←abs_signedMoment (q:=q)] at A B
  unfold smallPairGradient
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

private theorem smallPairGradient_shift_smooth {q e θ a d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) (hA : 0 < |a|-2*d) :
    |smallPairGradient q e θ a d s-e*signedMoment q a|≤
      e*((q-1)*(|a|-2*d)^(q-2)*(2*d)) := by
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have hsign (v : ℝ) (hv : |v|≤2*d) :
      ((|a|-2*d≤a ∧ |a|-2*d≤a+v) ∨
        (a≤ -(|a|-2*d) ∧ a+v≤ -(|a|-2*d))) := by
    obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
    rcases le_total 0 a with h | h
    · left; rw [abs_of_nonneg h]
      constructor <;> linarith only [hd₀,hv₀]
    · right; rw [abs_of_nonpos h]
      constructor <;> linarith only [hd₀,hv₁]
  let C := (q-1)*(|a|-2*d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hA.le _)
  have secant {v : ℝ} (hv : |v|≤2*d) :
      |signedMoment q (a+v)-signedMoment q a|≤C*(2*d) := by
    have H := signedMoment_lipschitz_separated hq hq₂ hA (hsign v hv)
    rw [add_sub_cancel_left] at H
    exact H.trans (mul_le_mul_of_nonneg_left hv hC)
  have e₀ : a-d+s=a+(-d+s) := by ring
  have e₁ : a+d+s=a+(d+s) := by ring
  have A := secant (v:= -d+s) (abs_le.mpr ⟨by linarith only [hs₀],by linarith only [hs₁,hd₀]⟩)
  have B := secant (v:= d+s) (abs_le.mpr ⟨by linarith only [hs₀,hd₀],by linarith only [hs₁]⟩)
  rw [←e₀] at A
  rw [←e₁] at B
  have E : smallPairGradient q e θ a d s-e*signedMoment q a=
      (e*θ)*(signedMoment q (a-d+s)-signedMoment q a)+
        (e*(1-θ))*(signedMoment q (a+d+s)-signedMoment q a) := by
    unfold smallPairGradient
    ring
  rw [E]
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

private theorem edgeGradient_split (q e σ η a t d s : ℝ) :
    edgeGradient q e σ η a t d s= -(σ*e*signedMoment q t)+
      largeShift q ((1-e+σ*e)/2) ((1-e-σ*e)/2) t s+smallPairGradient q e (edgeMix η) a d s := by
  unfold edgeGradient largeShift smallPairGradient
  ring


end HlawkaSchatten.Threshold

end

section

open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold

end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem rpow_quadratic_upper {q a x : ℝ} (hq : 1<q) (hq₂ : q≤2) (ha : 0<a) (hax : a≤x) :
    x^q≤a^q*(1+q*(x/a-1)+(q*(q-1)/2)*(x/a-1)^2) := by
  have hx : 0≤x := ha.le.trans hax
  have H := moment_taylor_upper_smooth (q:=q) (B:=a) (x:=a) (d:=x-a)
    hq hq₂ ha (Or.inl ⟨le_rfl,by linarith only [hax]⟩)
  rw [show a+(x-a)=x by ring] at H
  simp only [moment,abs_of_nonneg hx,abs_of_pos ha,signedMoment,if_pos ha.le] at H
  rw [Real.rpow_sub ha q 1,Real.rpow_sub ha q 2,Real.rpow_one,Real.rpow_two] at H
  convert H using 1
  field_simp [ha.ne'] <;> ring


/-- The table gives one power at the left endpoint of the mantissa cell.
    A quadratic upper Taylor bound handles every interior support value. -/
private theorem supportPowerUpper_sound {n : ℕ} {grid : PowerGrid n} {x q : ℚ}
    (hn : 0 < n) (hq : 1<q) (hq₂ : q≤2) (hg : grid.Valid q q)
    (c : MantissaCell n) (hc : c.Valid x) (hk : c.base.shift≤0) :
    (x:ℝ)^(q:ℝ)≤(supportPowerUpper grid c q : ℝ) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hq₂' : (q:ℝ)≤2 := by exact_mod_cast hq₂
  have hq₀ : 0<q := zero_lt_one.trans hq
  have ha : 0<(c.left:ℝ) := by
    unfold MantissaCell.left powerGridPoint
    push_cast
    positivity
  have hax : (c.left:ℝ)≤(c.mantissa:ℝ) := by exact_mod_cast hc.2.1
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hExp : ((2:ℝ)^c.base.shift)^(q:ℝ)=(2^(q:ℝ))^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul (by norm_num),Real.rpow_intCast]
  have hA := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  have hb := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hq₀
    (le_rfl : (q:ℝ)≤q) (le_rfl : (q:ℝ)≤q)
  rw [PowerGrid.last_is_two hn] at hb
  let B : ℝ := ((grid.cert (Fin.last n)).values.lo : ℝ)
  have hB : 0<B := by
    change (0:ℝ)<((grid.cert (Fin.last n)).values.lo:ℝ)
    exact_mod_cast hg.2
  have h₂ : (0:ℝ)<2^(q:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hScale : (2^(q:ℝ))^c.base.shift≤B^c.base.shift := by
    let k := -c.base.shift
    have hPow : B^k≤(2^(q:ℝ))^k := zpow_le_zpow_left₀ (neg_nonneg.mpr hk) hB.le (by simpa using hb.1)
    calc
      _ = ((2^(q:ℝ))^k)⁻¹ := by rw [←zpow_neg]; simp [k]
      _ ≤ (B^k)⁻¹ := (inv_le_inv₀ (zpow_pos h₂ _) (zpow_pos hB _)).mpr hPow
      _ = _ := by rw [←zpow_neg]; simp [k]
  have hd : 0≤(c.mantissa:ℝ)/(c.left:ℝ)-1 :=
    sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa using hax))
  have hpoly : 0≤1+(q:ℝ)*((c.mantissa:ℝ)/(c.left:ℝ)-1)+
      (q:ℝ)*(q-1)/2*((c.mantissa:ℝ)/(c.left:ℝ)-1)^2 := by positivity
  have hUpper := (rpow_quadratic_upper hq' hq₂' ha hax).trans
    (mul_le_mul_of_nonneg_right hA.2 hpoly)
  rw [hx,Real.mul_rpow (ha.le.trans hax) (zpow_nonneg (by norm_num) _),hExp]
  unfold supportPowerUpper
  push_cast
  exact mul_le_mul hUpper hScale (zpow_nonneg h₂.le _)
    (mul_nonneg (Real.rpow_nonneg ha.le _ |>.trans hA.2) hpoly)


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem SupportCertificate.sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ}
    (hn : 0<n) (hb : 1<b) (hq : 1<q) (hq₂ : q≤2) (hCoeff : b/(b-1)=q)
    (hg : grid.Valid q q) (s : SupportCertificate n) (hs : s.Valid grid q)
    {p : ℝ} (hp : 1<p) (hpb : p≤b) (x : Fin 3 → ℝ) :
    (∑ i,(s.weights i:ℝ)*x i)≤lpNorm p x := by
  have hb' : (1:ℝ)<b := by exact_mod_cast hb
  have hq' : (0:ℝ)<q := by exact_mod_cast zero_lt_one.trans hq
  have hord : (b:ℝ)/((b:ℝ)-1)=(q:ℝ) := by exact_mod_cast hCoeff
  apply DiagonalCutoff12.norm_support_interval hp hb' hpb (fun i => (s.weights i:ℝ)) x
  · intro i
    exact_mod_cast (hs.1 i).1
  rw [hord]
  have H (i : Fin 3) : |(s.weights i:ℝ)|^(q:ℝ)≤(s.powers i:ℝ) := by
    rcases (hs.1 i).2 with hz | h
    · simp only [hz.1,hz.2,Rat.cast_zero,abs_zero,Real.zero_rpow hq'.ne']
      exact le_rfl
    · have U := supportPowerUpper_sound hn hq hq₂ hg (s.cells i) h.1 h.2.1
      rw [Rat.cast_abs] at U
      exact U.trans (by exact_mod_cast h.2.2)
  exact (Finset.sum_le_sum fun i _ => H i).trans (by exact_mod_cast hs.2)



end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false







@[simp] private theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] private theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] private theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] private theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] private theorem dot_zero (z : Fin 16 → ℝ) : dotForm 0 z=0 := by simp [dotForm]

@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] private theorem dot_row (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (rowForm i) (chartPoint p X)=lpNorm p (X i) := by
  rw [rowForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_pairNorm (p : ℝ) (X : Matrix3) (i : Fin 3) :
    dotForm (pairNormForm i) (chartPoint p X)=lpNorm p (pair X i) := by
  rw [pairNormForm,dot_unit]
  fin_cases i <;> rfl

@[simp] private theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

@[simp] private theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] private theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

@[simp] private theorem dot_signedPair (p : ℝ) (X : Matrix3) (s : Fin 3 → Fin 3 → Bool) (i j : Fin 3) :
    dotForm (signedPairForm s i j) (chartPoint p X)=signedPair X s i j := by
  unfold signedPairForm
  rw [dot_mul_const,dot_pairCoord]
  cases h : s i j <;> simp [h,signedPair,signValue]


@[simp] private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

@[simp] private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

private theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide




private theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]


private theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private theorem RatioRanges.start_contains {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s) :
    (tailRatioRanges 1).Contains X o s := by
  intro i
  have H := h.chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
    And.intro (H.1.trans H.2.1) (And.intro H.2.2 (And.intro H.1 (H.2.1.trans H.2.2)))



private theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k



private theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]


private theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]


private theorem lpSupportRow_sound {n : ℕ} {grid : PowerGrid n} {b q : ℚ} (hn : 0<n) (hb : 1<b) (hq : 1<q)
    (hq₂ : q≤2) (hRatio : b/(b-1)=q) (hg : grid.Valid q q)
    (a : SupportCertificate n) (ha : a.Valid grid q) {p : ℝ} (hp : 1<p) (hpb : p≤b) (X : Matrix3)
    (kind : Fin 4) : (lpSupportRow a kind).eval (chartPoint p X)≤(lpSupportRow a kind).bound := by
  simp only [lpSupportRow,asRow_eval,asRow_bound]
  by_cases h : kind.val=3
  · have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (total X)
    simp only [h,if_true,dot_add,dot_sub,dot_mul_const,dot_total,dot_totalNorm,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · let i := Fin.ofNat 3 kind.val
    have H := SupportCertificate.sound hn hb hq hq₂ hRatio hg a ha hp hpb (X i)
    simp only [h,if_false,dot_add,dot_sub,dot_mul_const,dot_coord,dot_row,Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    dsimp only [i] at H
    linarith only [H]


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false




private theorem row_code_surj (o : Fin 3 → Fin 3) (s : Fin 3 → Bool) (ho : Function.Bijective o) :
    ∃ a : Fin 48, (fun i => rowOrder a i) = o ∧ rowSign a = s := by
  revert o s
  decide












private theorem normalized_row_0 :
    ∀ b : Fin 48, checkedWitness 0 b (readChoice 889816293470553058668858905627590135596923870787296269610542344535651337804211115784066366113004079875884948341172174019037549569 b)
      (readMove 9586976 b) := by decide

private theorem normalized_row_1 :
    ∀ b : Fin 48, checkedWitness 1 b (readChoice 2734687834695004492012859664830676032909286683576168213872018531586157503120683127833906592742893449271681535725378300101942105194 b)
      (readMove 707960165032718194969387881671376558142146 b) := by decide

private theorem normalized_row_2 :
    ∀ b : Fin 48, checkedWitness 2 b (readChoice 1801379098220965784289811835188333180231807758551473131634782793636836312760019117952309405432438662436525421194584422646261033535 b)
      (readMove 98025253619914826995761399000652147243050 b) := by decide

private theorem normalized_row_3 :
    ∀ b : Fin 48, checkedWitness 3 b (readChoice 3711319783520471516114898704232366366414695596884735828133328425982353128868553293534478662612545049051544199418751147057001867927 b)
      (readMove 98025289974866390941152404532301828468866 b) := by decide

private theorem normalized_row_4 :
    ∀ b : Fin 48, checkedWitness 4 b (readChoice 1345597613053320202845196515442527802103443961273402113679225258610472882338516323553945017062176667873852943699174394744420761130 b)
      (readMove 1555196847765307238155843528201715452778 b) := by decide

private theorem normalized_row_5 :
    ∀ b : Fin 48, checkedWitness 5 b (readChoice 3212130636101068833531660420129190783359470321039302165596141893219775524833860008990958557036884310135824177341566403423845547648 b)
      (readMove 1555196847765307238305430598740903469762 b) := by decide

private theorem normalized_row_6 :
    ∀ b : Fin 48, checkedWitness 6 b (readChoice 2278864124576720157982862007200634995880389544739581724878994940447205066285480383816433629319264119076004125600480360307266508885 b)
      (readMove 1555196847765649968646132603482496215082 b) := by decide

private theorem normalized_row_7 :
    ∀ b : Fin 48, checkedWitness 7 b (readChoice 4232212637068564752961409330568881811294895343264799145633099595298138942555901320559444099581510680898698716703507430789522741423 b)
      (readMove 1555196847765649968646132612398571856002 b) := by decide

private theorem normalized_row_8 :
    ∀ b : Fin 48, checkedWitness 8 b (readChoice 4579474594844631541082404199594903087332300033630206355075341540825393920303152143718470765856369989100541468649856616501136643586 b)
      (readMove 6371641485294441118106629716861272936565025 b) := by decide

private theorem normalized_row_9 :
    ∀ b : Fin 48, checkedWitness 9 b (readChoice 5946903169075930596581633625051598997908958116571831568656941054866199383782777654245465674983590302511449649915834831579946472966 b)
      (readMove 6371641485294441118106629716852336982278921 b) := by decide

private theorem normalized_row_10 :
    ∀ b : Fin 48, checkedWitness 10 b (readChoice 4883329139072514285569936764212793660409952259524778035695901885569272785091631772984104526777108742449931579555867811548567230467 b)
      (readMove 6371641485294463754724490935162881512196193 b) := by decide

private theorem normalized_row_11 :
    ∀ b : Fin 48, checkedWitness 11 b (readChoice 6250757713303813341069166189669489570986610341496962242630743812562344212628782824861676473847588080691023375883314194267884804103 b)
      (readMove 6371641485294463754724490935152968452850249 b) := by decide

private theorem normalized_row_12 :
    ∀ b : Fin 48, checkedWitness 12 b (readChoice 5273998510397399255419071549047573760600135528133010149723551153022175832338351044191693674762183466183367286229095470110362360324 b)
      (readMove 200916079089953 b) := by decide

private theorem normalized_row_13 :
    ∀ b : Fin 48, checkedWitness 13 b (readChoice 6663046341502934684092406247952915107135806548282147220650445032938698444467979536360441444481679564679581460248304175192654797320 b)
      (readMove 191018052129545 b) := by decide

private theorem normalized_row_14 :
    ∀ b : Fin 48, checkedWitness 14 b (readChoice 5491037565183712698900283250667179995265920816185806571082705691433592326437350011833083098577581830413645109023189572480106028037 b)
      (readMove 6371641485294441118106629716852337256306785 b) := by decide

private theorem normalized_row_15 :
    ∀ b : Fin 48, checkedWitness 15 b (readChoice 6858466139415011754399512676123875905842578899127431784664305205474397789916975522360077529948857446696530179794110006625586437129 b)
      (readMove 6371641485294441118106629716780851545805385 b) := by decide

private theorem normalized_row_16 :
    ∀ b : Fin 48, checkedWitness 16 b (readChoice 7162235405806486478013343418926019599540994012377348868195628068731202059571687991139987654221049875190685086327882891974071606794 b)
      (readMove 6371638447059078777613326514369564144453921 b) := by decide

private theorem normalized_row_17 :
    ∀ b : Fin 48, checkedWitness 17 b (readChoice 7487878106708633962766187842229603211426755220970369487316747492657040869889522174362494227157553211625897207020492440113140784652 b)
      (readMove 6371641485294475073648528513521302520252681 b) := by decide

private theorem normalized_row_18 :
    ∀ b : Fin 48, checkedWitness 18 b (readChoice 7683128342471062264524386417461525158497939864107963463345577950170034475454342328979085407014857094087306793802277504335584748046 b)
      (readMove 33959839399874728649543795297 b) := by decide

private theorem normalized_row_19 :
    ∀ b : Fin 48, checkedWitness 19 b (readChoice 8138994608712900564422031065833996192792991700477735225067786333500986255722732126335630708969022376054144179450107205684548919824 b)
      (readMove 6371641105515070343147550167269862155797065 b) := by decide

private theorem normalized_row_20 :
    ∀ b : Fin 48, checkedWitness 20 b (readChoice 7249050895253109106349787031421823316313983167748160801501476523415829079110542357943895623555814351752766690236809083231774498827 b)
      (readMove 6371641105515090459059447261385711579961633 b) := by decide

private theorem normalized_row_21 :
    ∀ b : Fin 48, checkedWitness 21 b (readChoice 7748324575043448518928200653957654209648806004098878522249725834523371765345340446134163975672603006694647475545753195354296999949 b)
      (readMove 6371641485294477587600307222432858321754377 b) := by decide

private theorem normalized_row_22 :
    ∀ b : Fin 48, checkedWitness 22 b (readChoice 8030390300247446121692720092187860495131857592860298741289607214694822510919415302028730874917680069735121375521005848756292477967 b)
      (readMove 54071453629546021095955894881 b) := by decide

private theorem normalized_row_23 :
    ∀ b : Fin 48, checkedWitness 23 b (readChoice 8225810098159523191999895424093851776957517981844620845683892632374329558391665998999975575512234099026627812054140169272294171665 b)
      (readMove 6371641105515072857098166731304774255546953 b) := by decide

private theorem normalized_row_24 :
    ∀ b : Fin 48, checkedWitness 24 b (readChoice 8225427174545370254635313673844518672304563522611962594110546811936094963028453164792647535973813480005724167894385910131839788562 b)
      (readMove 9558989677108406172568390762515217857530145 b) := by decide

private theorem normalized_row_25 :
    ∀ b : Fin 48, checkedWitness 25 b (readChoice 8139287949226951253118573301167448716643222693596736193194566707131391379634089470511576625708974164489025902238458461886391576083 b)
      (readMove 9558993667383706523424327847788757189282057 b) := by decide

private theorem normalized_row_26 :
    ∀ b : Fin 48, checkedWitness 26 b (readChoice 7747607497316094973144290952438805636280469953135573198624356157346691614289874574378999612530408699904876535025109110459369318934 b)
      (readMove 9557486257917328681404464206464689400857185 b) := by decide

private theorem normalized_row_27 :
    ∀ b : Fin 48, checkedWitness 27 b (readChoice 7488515536539769616182543586878175629972229529650434772939982272475512580099287261772192861846106687574121628253664255018229099031 b)
      (readMove 9557486312433907604543348569084086712681033 b) := by decide

private theorem normalized_row_28 :
    ∀ b : Fin 48, checkedWitness 28 b (readChoice 8029583474502158400534116125031888105735331727225967692738135182739793105025762481245784908046391487579194965342482244394656786452 b)
      (readMove 15829547003573735664111176646982274867304737 b) := by decide

private theorem normalized_row_29 :
    ∀ b : Fin 48, checkedWitness 29 b (readChoice 7683676355456547280388420925241101341915135871750779043661969791862564465914364597193316900531278539833049606402014814646773278741 b)
      (readMove 15829546920537547960717177924272572899301641 b) := by decide

private theorem normalized_row_30 :
    ∀ b : Fin 48, checkedWitness 30 b (readChoice 7248757719680898581241416251995585513744387637317256173505128496729460772830389929937300243204199526388887305234349497783379618840 b)
      (readMove 9655463644561738303608077407249049541972577 b) := by decide

private theorem normalized_row_31 :
    ∀ b : Fin 48, checkedWitness 31 b (readChoice 7162618163190196041143773946108296203818599848637755977253800589960839984683817939683471832169980011607181715076894458296706853913 b)
      (readMove 9655462979946056498301491033211349076578889 b) := by decide

private theorem normalized_row_32 :
    ∀ b : Fin 48, checkedWitness 32 b (readChoice 6857068906740559007259419590141135728504247381613058229072684097297654584580263184570735255316182224638015967856582010291985903130 b)
      (readMove 9644596161300652385514346895071686614468897 b) := by decide

private theorem normalized_row_33 :
    ∀ b : Fin 48, checkedWitness 33 b (readChoice 6252067762564938679114314607252269074354566604187191965709261426632424330341020647162083668946294074075163984297123762266782887452 b)
      (readMove 9568354259719565687756041185198676506723081 b) := by decide

private theorem normalized_row_34 :
    ∀ b : Fin 48, checkedWitness 34 b (readChoice 6661524339842472783894346582500915679865495185414498920167940783586406361381936478112936168910292180562293725181458439675470475291 b)
      (readMove 15134010036162081193261047913548138744531041 b) := by decide

private theorem normalized_row_35 :
    ∀ b : Fin 48, checkedWitness 35 b (readChoice 5948089276637139421608177389134136164698163086946093318936246810587982400549539580206697512710748592007191557802246867899376791581 b)
      (readMove 10254530988886214618978935728934986875814473 b) := by decide

private theorem normalized_row_36 :
    ∀ b : Fin 48, checkedWitness 36 b (readChoice 5489724865404478082247653910049010136830539702728616036280882910697582976428737605334381305594461148951967899648781872531324334622 b)
      (readMove 9644596160651574978678908420537658938530081 b) := by decide

private theorem normalized_row_37 :
    ∀ b : Fin 48, checkedWitness 37 b (readChoice 4884723803699463236703315590100801113415856102221606395656485425039977256671827103828094193965098013999356199790204530826988548640 b)
      (readMove 9568354254527263356125963805786857917420297 b) := by decide

private theorem normalized_row_38 :
    ∀ b : Fin 48, checkedWitness 38 b (readChoice 5272518899152753876726091150460123163025589562033402097750934601656185469414842713562781703881601268977220443263237925104462132255 b)
      (readMove 15134009994623705657669541557477472601413729 b) := by decide

private theorem normalized_row_39 :
    ∀ b : Fin 48, checkedWitness 39 b (readChoice 4580703010351051405013246869270233506785460581418551664933779894585977910349283905212848998200195114564220468288815612201891853345 b)
      (readMove 10254530656579216852661567446861296311767625 b) := by decide

private theorem normalized_row_40 :
    ∀ b : Fin 48, checkedWitness 40 b (readChoice 4231151052650922369004549594702813636257923839386789052221555939634680586010196111908366374130747224307564908072453406184022537762 b)
      (readMove 15929101049586603302379751611496576930957601 b) := by decide

private theorem normalized_row_41 :
    ∀ b : Fin 48, checkedWitness 41 b (readChoice 3712246827661083102894283015659225529153214885050253552482570699921224271483957028469304609755883077028811458185840104774274709027 b)
      (readMove 15221122322104027216007019989052560717793545 b) := by decide

private theorem normalized_row_42 :
    ∀ b : Fin 48, checkedWitness 42 b (readChoice 3211161449103632844420698640470642829148246717724441734636363301422445893577932565499031625274024210790148141683820370349585922084 b)
      (readMove 15918041545467108732187448312153909226521185 b) := by decide

private theorem normalized_row_43 :
    ∀ b : Fin 48, checkedWitness 43 b (readChoice 2735580023466318646669662025887287795068617671531810357626809437175702155250486766324123302882109890908653517888155130297430898725 b)
      (readMove 15132648865805262711423141301480033524793929 b) := by decide

private theorem normalized_row_44 :
    ∀ b : Fin 48, checkedWitness 44 b (readChoice 2277887486230382641943421177969246120389205307650327018373497475817845880253899176489928623380911407094175154219547518227119143462 b)
      (readMove 15918212013845110994091994509019891575855393 b) := by decide

private theorem normalized_row_45 :
    ∀ b : Fin 48, checkedWitness 45 b (readChoice 1802263918112721800312684620054672170710800395057216849145581080845506029300617906305656979923568115288483864088335527783972010535 b)
      (readMove 15134010036172244691879855140970911150414089 b) := by decide

private theorem normalized_row_46 :
    ∀ b : Fin 48, checkedWitness 46 b (readChoice 1344585787838516520499396073632853270751685224373782015882967760949614445373014585857457102070716387565040917031720259597399292968 b)
      (readMove 15221143258013026410928823663812099220738657 b) := by decide

private theorem normalized_row_47 :
    ∀ b : Fin 48, checkedWitness 47 b (readChoice 890750706923732785387734584367149172452347219186388219335119705740664540754468245406492613742821339571232043050634664749524909097 b)
      (readMove 9557462566172606577953578280996394439578185 b) := by decide

private theorem normalize_pattern (a b : Fin 48) :
    goodPattern (startPattern a b) ∨
      ∃ (r : Fin 6) (i : Fin 409), moved a b r = representativePattern i := by
  suffices hc : ∃ (cert : ℕ) (r : Fin 6), checkedWitness a b cert r by
    obtain ⟨cert,r,hh⟩ := hc
    by_cases ht : 0 < cert ∧ cert ≤ 409
    · exact Or.inr ⟨r,⟨cert-1,by omega⟩,by simpa only [checkedWitness,dif_pos ht] using hh⟩
    · exact Or.inl (by simpa only [checkedWitness,dif_neg ht] using hh)
  fin_cases a
  · exact ⟨_,_,normalized_row_0 b⟩
  · exact ⟨_,_,normalized_row_1 b⟩
  · exact ⟨_,_,normalized_row_2 b⟩
  · exact ⟨_,_,normalized_row_3 b⟩
  · exact ⟨_,_,normalized_row_4 b⟩
  · exact ⟨_,_,normalized_row_5 b⟩
  · exact ⟨_,_,normalized_row_6 b⟩
  · exact ⟨_,_,normalized_row_7 b⟩
  · exact ⟨_,_,normalized_row_8 b⟩
  · exact ⟨_,_,normalized_row_9 b⟩
  · exact ⟨_,_,normalized_row_10 b⟩
  · exact ⟨_,_,normalized_row_11 b⟩
  · exact ⟨_,_,normalized_row_12 b⟩
  · exact ⟨_,_,normalized_row_13 b⟩
  · exact ⟨_,_,normalized_row_14 b⟩
  · exact ⟨_,_,normalized_row_15 b⟩
  · exact ⟨_,_,normalized_row_16 b⟩
  · exact ⟨_,_,normalized_row_17 b⟩
  · exact ⟨_,_,normalized_row_18 b⟩
  · exact ⟨_,_,normalized_row_19 b⟩
  · exact ⟨_,_,normalized_row_20 b⟩
  · exact ⟨_,_,normalized_row_21 b⟩
  · exact ⟨_,_,normalized_row_22 b⟩
  · exact ⟨_,_,normalized_row_23 b⟩
  · exact ⟨_,_,normalized_row_24 b⟩
  · exact ⟨_,_,normalized_row_25 b⟩
  · exact ⟨_,_,normalized_row_26 b⟩
  · exact ⟨_,_,normalized_row_27 b⟩
  · exact ⟨_,_,normalized_row_28 b⟩
  · exact ⟨_,_,normalized_row_29 b⟩
  · exact ⟨_,_,normalized_row_30 b⟩
  · exact ⟨_,_,normalized_row_31 b⟩
  · exact ⟨_,_,normalized_row_32 b⟩
  · exact ⟨_,_,normalized_row_33 b⟩
  · exact ⟨_,_,normalized_row_34 b⟩
  · exact ⟨_,_,normalized_row_35 b⟩
  · exact ⟨_,_,normalized_row_36 b⟩
  · exact ⟨_,_,normalized_row_37 b⟩
  · exact ⟨_,_,normalized_row_38 b⟩
  · exact ⟨_,_,normalized_row_39 b⟩
  · exact ⟨_,_,normalized_row_40 b⟩
  · exact ⟨_,_,normalized_row_41 b⟩
  · exact ⟨_,_,normalized_row_42 b⟩
  · exact ⟨_,_,normalized_row_43 b⟩
  · exact ⟨_,_,normalized_row_44 b⟩
  · exact ⟨_,_,normalized_row_45 b⟩
  · exact ⟨_,_,normalized_row_46 b⟩
  · exact ⟨_,_,normalized_row_47 b⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000


private theorem tripleDeficit_transform (p K : ℝ) (r c : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (X : Matrix3) : tripleDeficit p K (transform r c s X)=tripleDeficit p K X := by
  have form (R : Matrix3) : tripleDeficit p K R=(2*K-1)*(∑ i,lpNorm p (R i))-
      K*(∑ i,lpNorm p (pair R i))+lpNorm p (total R) := by
    rw [tripleDeficit,HlawkaSchatten.DiagonalConstruction.hlawkaDeficit_eq]
    simp only [HlawkaSchatten.tripleGap,HlawkaSchatten.pairGapSum,HlawkaSchatten.pairGap,
      total_eq,pair0,pair1,pair2,Fin.sum_univ_three]
    ring
  have ht : lpNorm p (total (transform r c s X))=lpNorm p (total X) := by
    rw [total_transform,norm_transform]
  have hp (i : Fin 3) : lpNorm p (pair (transform r c s X) i)=lpNorm p (pair X (r i)) := by
    rw [pair_transform,norm_transform]
  have hr (i : Fin 3) : lpNorm p (transform r c s X i)=lpNorm p (X (r i)) := norm_transform p c s _
  rw [form,form,ht]
  simp only [hp,hr,Equiv.sum_comp r (fun i => lpNorm p (X i)),
    Equiv.sum_comp r (fun i => lpNorm p (pair X i))]

private theorem positive_chart_of_adverse_exclusions {p k A d K B C : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hX : OrderedChart p k A d X orders signs) (hFine : RawFrame p K B X)
    (hF : tripleDeficit p C X < 0)
    (exclude : ∀ (i : Fin 409) (Y : Matrix3),
      OrderedChart p k A d Y (representativePattern i).1 (representativePattern i).2 → False) :
    ∃ Y o, PositiveOrdered p k A d Y o ∧ RawFrame p K B Y ∧ tripleDeficit p C Y < 0 := by
  let e := Equiv.refl (Fin 3)
  let c := Equiv.ofBijective (orders 0) (hX.permutation 0)
  let s (j : Fin 3) := signs 0 (c j)
  let Y := transform e c s X
  let o (i j : Fin 3) := c.symm (orders i j)
  let g (i j : Fin 3) := signs i (c j) == s j
  have hY : OrderedChart p k A d Y o g := orderedChart_transform hX e c s
  have hFineY : RawFrame p K B Y := rawFrame_transform hFine e c s
  have hFY : tripleDeficit p C Y < 0 := by
    change tripleDeficit p C (transform e c s X)<0
    rwa [tripleDeficit_transform]
  have ho₀ (j : Fin 3) : o 0 j=j := c.symm_apply_apply j
  have hg₀ (j : Fin 3) : g 0 j=true := by simp [g,s]
  obtain ⟨a,ho₁,hg₁⟩ := row_code_surj (o 1) (g 1) (hY.permutation 1)
  obtain ⟨b,ho₂,hg₂⟩ := row_code_surj (o 2) (g 2) (hY.permutation 2)
  have hor : o=(startPattern a b).1 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowOrder,permutation3] using ho₀ j
    · exact congrFun ho₁.symm j
    · exact congrFun ho₂.symm j
  have hsign : g=(startPattern a b).2 := by
    funext i j
    fin_cases i
    · simpa [startPattern,pattern,rowSign] using hg₀ j
    · exact congrFun hg₁.symm j
    · exact congrFun hg₂.symm j
  have hY' : OrderedChart p k A d Y (startPattern a b).1 (startPattern a b).2 := by
    rwa [← hor,← hsign]
  rcases normalize_pattern a b with good | ⟨r,i,hr⟩
  · have hg (i j : Fin 3) : g i j=true := by rw [hsign]; exact good.2 i j
    have hi : Function.Injective (fun i => o i 0) := by rw [hor]; exact good.1
    let c' := Equiv.ofBijective (fun i => o i 0) hi.bijective_of_finite
    let o' (i j : Fin 3) := c'.symm (o i j)
    let Y' := transform e c' (fun _ => true) Y
    have HT := orderedChart_transform hY e c' (fun _ => true)
    have hO : OrderedChart p k A d Y' o' (fun _ _ => true) := by
      simpa only [e,Y',o',Equiv.refl_apply,hg,beq_self_eq_true] using HT
    refine ⟨Y',o',⟨hO,fun i => c'.symm_apply_apply i⟩,
      rawFrame_transform hFineY e c' (fun _ => true),?_⟩
    change tripleDeficit p C (transform e c' (fun _ => true) Y)<0
    rwa [tripleDeficit_transform]
  · let r' := permutation3 r
    let rows : Fin 3 → Fin 48 := ![0,a,b]
    let c' := rowOrder (rows (r' 0))
    let s' (j : Fin 3) := (startPattern a b).2 (r' 0) (c' j)
    have HT : OrderedChart p k A d (transform r' c' s' Y) (moved a b r).1 (moved a b r).2 :=
      orderedChart_transform hY' r' c' s'
    rw [hr] at HT
    exact (exclude i _ HT).elim

private theorem exists_two_images (i j : Fin 3) (hij : i≠j) :
    ∃ r : Fin 6, permutation3 r 0=i ∧ permutation3 r 1=j := by
  revert i j
  decide

private theorem exists_image (i : Fin 3) : ∃ r : Fin 6, permutation3 r 0=i := by
  revert i
  decide

private theorem positive_chart_conjugate {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (r : Equiv.Perm (Fin 3)) :
    PositiveOrdered p k A d (transform r r (fun _ => true) Y) (fun i j => r.symm (o (r i) j)) := by
  constructor
  · simpa only [beq_self_eq_true] using orderedChart_transform hY.1 r r (fun _ => true)
  · intro i; change r.symm (o (r i) 0) = i; rw [hY.2,r.symm_apply_apply]

private theorem positive_chart_all_tails {p k A d rho : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o)
    (base : ∀ (W : Matrix3) (q : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k A d W q → pair W 0 1 ≤ rho*pair W 0 0) :
    ∀ i j, i≠j → pair Y i j ≤ rho*pair Y i i := by
  intro i j hij
  obtain ⟨index,hi,hj⟩ := exists_two_images i j hij
  have H := base _ _ (positive_chart_conjugate hY (permutation3 index))
  simpa only [pair_transform,signValue,if_true,one_mul,hi,hj] using H


private theorem positive_chart_box {p k A d rho ell u v w : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) (ht : SmallPairTails rho Y)
    (base : ∀ (W : Matrix3) (q : Fin 3 → Fin 3 → Fin 3),
      PositiveOrdered p k A d W q → SmallPairTails rho W →
      (-u≤W 0 0 ∧ W 0 0≤ -ell) ∧ (v≤W 0 1 ∧ W 0 1≤w)) :
    ∀ i j, if i=j then -u≤Y i j ∧ Y i j≤ -ell else v≤Y i j ∧ Y i j≤w := by
  have h (r : Equiv.Perm (Fin 3)) : SmallPairTails rho (transform r r (fun _ => true) Y) := by
    intro i j hne
    simpa only [pair_transform,signValue,if_true,one_mul] using ht (r i) (r j) (r.injective.ne hne)
  intro i j
  by_cases he : i=j
  · subst j
    obtain ⟨idx,hi⟩ := exists_image i
    have H := base _ _ (positive_chart_conjugate hY (permutation3 idx)) (h _)
    simpa only [if_true,transform,signValue,one_mul,hi] using H.1
  · obtain ⟨idx,hi,hj⟩ := exists_two_images i j he
    have H := base _ _ (positive_chart_conjugate hY (permutation3 idx)) (h _)
    simpa only [he,if_false,transform,signValue,if_true,one_mul,hi,hj] using H.2

private theorem positive_chart_refine {p k A d K B D : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hp : 0<p) (hD : 0≤D) (hd : D*(3:ℝ)^(1/p)≤1)
    (hX : PositiveOrdered p k A d X o) (hFine : RawFrame p K B X) :
    PositiveOrdered p K B D X o := by
  refine ⟨⟨hFine,hX.1.permutation,?_,hX.1.ordered⟩,hX.2⟩
  intro i
  have hmax (j : Fin 3) : |pair X i j|≤|pair X i (o i 0)| := by
    have hv := chart_maximal hX.1 i j
    simp only [signedPair,signValue,if_true,one_mul] at hv
    exact hv.trans (le_abs_self _)
  have hn := HlawkaSchatten.DiagonalCutoff8.norm_le_three_root_max hp (pair X i) (o i 0) hmax
  have h := mul_le_mul_of_nonneg_left hn hD
  have h' := mul_le_mul_of_nonneg_right hd (abs_nonneg (pair X i (o i 0)))
  have hNon := positive_chart_nonnegative hX.1 i (o i 0)
  simp only [signedPair,signValue,if_true,one_mul]
  rw [abs_of_nonneg hNon] at h h'
  nlinarith only [h,h']

private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩

private theorem positive_chart_eight_orders {p k A d : ℝ} {Y : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩




private theorem RectangleCap.sound {C : RectangleCap} {p a : ℝ} (ha : 1≤a) (hpa : a≤p) (hC : C.Valid a)
    {θ : ChartParameters} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hX : ChartFacts θ p X o s) {R : RatioRanges} (hr : R.Contains X o s) (i : Fin 3)
    (he : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have B := hr i
  rw [he] at B
  apply capRow_sound C.affine i
  exact chart_rectangle_cap (c:=(C.affine.constant:ℝ)) (b:=(C.affine.middle:ℝ)) (b':=(C.affine.small:ℝ))
    ha hpa (by exact_mod_cast hC.1) (by exact_mod_cast hC.2.1)
    hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2 X o s hX.chart i hm B.1 B.2.1 B.2.2.1 B.2.2.2







private theorem eq_ratioBounds {a b : RatioBounds}
    (h : a.loM=b.loM ∧ a.hiM=b.hiM ∧ a.loS=b.loS ∧ a.hiS=b.hiS) : a=b := by
  cases a
  cases b
  simp only [RatioBounds.mk.injEq]
  exact h



private theorem ChartRule.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (r : ChartRule ns nc) (hv : r.Valid M R) :
    (r.row M R).eval (chartPoint p X)≤(r.row M R).bound := by
  cases r with
  | base t => exact t.sound h.chart
  | ratio i s b => exact ratioRow_sound hR p i s b
  | cap i j =>
      exact RectangleCap.sound h.exponentLower h.aLeP (h.capValid j) h.chart hR i
        (eq_ratioBounds hv) (h.mainPos i)
  | support j =>
      exact lpSupportRow_sound h.gridSize h.exponentUpper h.qGt h.qLeTwo h.conjugate
        h.gridValid (M.support j).witness (h.supportValid j) h.pGt h.pLeB X (M.support j).kind
  | extra => exact h.extraHolds








private theorem ReplayLeaf.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (c : ReplayLeaf ns nc) (hc : c.Valid M R) : False := by
  have hA : (M.parameters.A:ℝ)≤3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3-6*M.parameters.k<c.lower := by simpa only [ho,if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb]) (by simpa only [ReplayLeaf.goal,ho,if_true] using H)
  · have hb : 0<c.lower := by simpa only [ho,Bool.false_eq_true,if_false] using hc.1
    have hB : (0:ℝ)<c.lower := by exact_mod_cast hb
    simp only [ReplayLeaf.goal,ho,Bool.false_eq_true,if_false,asRow_eval,dot_zero,asRow_bound,Rat.cast_neg] at H
    linarith only [H,hB]





private theorem ChartTree.sound {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {p a : ℝ} {b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ChartReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.orders M.signs) (t : ChartTree ns nc) (ht : t.Valid M R) : False := by
  induction t generalizing R with
  | split i s u v left right =>
    rcases R.covers_bisection hR i s with a | b
    · exact left a ht.1
    · exact right b ht.2
  | order i =>
    have hr : ((R i).hiM:ℝ)<(R i).loS := by exact_mod_cast ht
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hr (h.mainPos i))
  | leaf l => exact l.sound h hR ht


private theorem listBound_eq {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ) (goal : Row 16) :
    listBound rows weights goal=certificateBound rows weights 3 goal := by
  simp only [listBound,certificateBound,combined,List.sum_ofFn]


private theorem ReplayLeaf.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc} {R : RatioRanges}
    (l : ReplayLeaf ns nc) (h : l.check M R=true) : l.Valid M R := by
  simp only [ReplayLeaf.check,Bool.and_eq_true] at h
  refine ⟨?_,?_,?_⟩
  · by_cases ho : l.objective=true
    · simp only [ho,if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho,Bool.false_eq_true,if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← listBound_eq]
    exact of_decide_eq_true h.2


private theorem ChartTree.valid_of_check {n ns nc : ℕ} {M : ChartReplay n ns nc}
    {R : RatioRanges} (t : ChartTree ns nc) (ht : t.check M R=true) : t.Valid M R := by
  induction t generalizing R with
  | split i s u v left right =>
    exact ⟨left (Bool.and_eq_true_iff.mp ht).1,right (Bool.and_eq_true_iff.mp ht).2⟩
  | order i => exact of_decide_eq_true ht
  | leaf l => exact l.valid_of_check ht


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem affine_norm_segment {a l u x α β γ δ c b b' : ℝ} (ha : 1≤a)
    (hL : l≤x) (hU : x≤u)
    (hl : lpNorm a ![1,α*l+β,γ*l+δ]≤c+b*(α*l+β)+b'*(γ*l+δ))
    (hu : lpNorm a ![1,α*u+β,γ*u+δ]≤c+b*(α*u+β)+b'*(γ*u+δ)) :
    lpNorm a ![1,α*x+β,γ*x+δ]≤c+b*(α*x+β)+b'*(γ*x+δ) := by
  rcases eq_or_lt_of_le (hL.trans hU) with h | h
  · have hx : x=l := le_antisymm (by simpa only [←h] using hU) hL
    simpa only [hx] using hl
  let t := (x-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hU _)
  have hx : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  have eqV : (1-t) • ![1,α*l+β,γ*l+δ]+t • ![1,α*u+β,γ*u+δ]=
      ![1,α*x+β,γ*x+δ] := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>
      first | (rw [←hx]; ring) | ring
  have H := (convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha).2 (Set.mem_univ ![1,α*l+β,γ*l+δ])
    (Set.mem_univ ![1,α*u+β,γ*u+δ]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [eqV] at H
  calc
    _ ≤ _ := H
    _ ≤ (1-t)*(c+b*(α*l+β)+b'*(γ*l+δ))+t*(c+b*(α*u+β)+b'*(γ*u+δ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left hu ht₀)
    _ = _ := by rw [←hx]; ring


/-- A norm cap on a rectangle intersected with the ordered half-plane `y ≤ x`. -/
private theorem lpNorm_affine_clipped_rectangle {p a l u l' u' c b b' x y : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    (hxL : l≤x) (hxU : x≤u) (hyL : l'≤y) (hyU : y≤u') (ho : y≤x) :
    lpNorm p ![1,x,y]≤c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hx : max l l'≤x := max_le hxL (hyL.trans ho)
  have lower : BelowPairCap a c b b' x l' := by
    simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
      affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=l') ha hx hxU
        (by simpa [BelowPairCap] using hLower.1) (by simpa [BelowPairCap] using hLower.2)
  have upper : BelowPairCap a c b b' x (min x u') := by
    rcases le_total x u' with h | h
    · rw [min_eq_left h]
      have hx' := le_min hxU h
      have H := hDiagonal (hx.trans hx')
      simpa only [BelowPairCap,one_mul,add_zero] using
        affine_norm_segment (α:=1) (β:=0) (γ:=1) (δ:=0) ha hx hx'
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
    · rw [min_eq_right h]
      have hx' := max_le hxL h
      have H := hUpper (hx'.trans hxU)
      simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
        affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=u') ha hx' hxU
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
  simpa only [one_mul,add_zero,zero_mul,zero_add] using
    affine_norm_segment (α:=0) (β:=x) (γ:=1) (δ:=0) ha hyL (le_min ho hyU)
      (by simpa [BelowPairCap] using lower) (by simpa [BelowPairCap] using upper)

/-- The clipped-box cap rescales from pair-coordinate ratios to a physical chart row. -/
private theorem chart_clipped_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hx : OrderedChart p k A d X o s) (i : Fin 3) (hm : 0<signedPair X s i (o i 0))
    (hZ : l*signedPair X s i (o i 0)≤signedPair X s i (o i 1))
    (hZZ : signedPair X s i (o i 1)≤u*signedPair X s i (o i 0))
    (hW : l'*signedPair X s i (o i 0)≤signedPair X s i (o i 2))
    (hWW : signedPair X s i (o i 2)≤u'*signedPair X s i (o i 0)) :
    lpNorm p (pair X i)≤c*signedPair X s i (o i 0)+b*signedPair X s i (o i 1)+
      b'*signedPair X s i (o i 2) := by
  let M := signedPair X s i (o i 0)
  let U := signedPair X s i (o i 1)
  let V := signedPair X s i (o i 2)
  have hM : 0<M := hm
  have ho : V/M≤U/M := div_le_div_of_nonneg_right (hx.ordered i).2.1 hM.le
  have h := lpNorm_affine_clipped_rectangle ha hap hLower hDiagonal hUpper
    ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
    ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW) ho
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i)≤c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V]≤c*M+b*U+b'*V
  rw [← hs,lpNorm_smul (by linarith only [ha,hap] : 0<p),abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2



private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2




private theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB




private theorem RectanglePowerData.sound {caps : Fin 4 → VertexPowerData} {C : RectangleCap} {p : ℚ}
    (h : RectanglePowerData.Valid caps C p) : C.Valid (p:ℝ) := by
  have corner {v : VertexPowerData} {x y : ℚ} (H : v.Valid p x y (C.value x y)) :
      C.Corner (p:ℝ) x y := by
    unfold RectangleCap.Corner
    have hv := VertexPowerData.sound H
    unfold RectangleCap.value at hv
    push_cast at hv
    exact hv
  exact ⟨h.1,h.2.1,corner h.2.2.1,corner h.2.2.2.1,corner h.2.2.2.2.1,corner h.2.2.2.2.2⟩


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000



private theorem ClippedCapPowers.at_vertex {v : VertexPowerData} {C : RectangleCap} {a x y : ℚ}
    (h : v.Valid a x y (C.value x y)) :
    BelowPairCap a C.affine.constant C.affine.middle C.affine.small x y := by
  have hv := VertexPowerData.sound h
  unfold RectangleCap.value at hv
  push_cast at hv
  exact hv

private theorem clipped_cap_row_sound {data : Fin 6 → VertexPowerData} {C : RectangleCap} {a : ℚ}
    {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {R : RatioRanges} (hData : ClippedCapPowers.Valid data C a) (ha : (1:ℝ)≤a) (hap : (a:ℝ)≤p)
    (hX : OrderedChart p k A d X o s) (hR : R.Contains X o s) (i : Fin 3)
    (hDomain : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have qi := hR i
  rw [hDomain] at qi
  have hLower := And.intro (ClippedCapPowers.at_vertex hData.1) (ClippedCapPowers.at_vertex hData.2.1)
  have hDiag (h : max C.domain.loM C.domain.loS≤min C.domain.hiM C.domain.hiS) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.1 h).1) (ClippedCapPowers.at_vertex (hData.2.2.1 h).2)
  have hUpper (h : max C.domain.loM C.domain.hiS≤C.domain.hiM) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.2 h).1) (ClippedCapPowers.at_vertex (hData.2.2.2 h).2)
  exact capRow_sound C.affine i (chart_clipped_rectangle_cap ha hap
    (by simpa only [Rat.cast_max] using hLower)
    (fun h => by simpa only [Rat.cast_max,Rat.cast_min] using hDiag (by exact_mod_cast h))
    (fun h => by simpa only [Rat.cast_max] using hUpper (by exact_mod_cast h))
    hX i hm qi.1 qi.2.1 qi.2.2.1 qi.2.2.2)






private theorem ratioBounds_match {L U : RatioBounds}
    (h : L.loM=U.loM ∧ L.hiM=U.hiM ∧ L.loS=U.loS ∧ L.hiS=U.hiS) : L=U := by
  cases L
  cases U
  simpa only [RatioBounds.mk.injEq] using h


private theorem ClippedChartRule.sound {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb} {p : ℝ}
    {a b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ClippedReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (r : ClippedChartRule ns nc nb) (valid : r.Valid M R) :
    (r.row M R).eval (chartPoint p X)≤(r.row M R).bound := by
  cases r with
  | core r => exact r.sound h.core hR valid
  | bank j => exact h.bank j
  | cap i j =>
    exact clipped_cap_row_sound (h.caps j) h.core.exponentLower h.core.aLeP
      h.core.chart.chart hR i (ratioBounds_match valid) (h.core.mainPos i)







private theorem ClippedReplayLeaf.sound {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb} {p : ℝ}
    {a b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ClippedReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (c : ClippedReplayLeaf ns nc nb) (hc : c.Valid M R) : False := by
  have hA : (M.core.parameters.A:ℝ)≤3 := by exact_mod_cast h.core.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.core.chart.pOne h.core.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective=true
  · have hb : 3-6*M.core.parameters.k<c.lower := by simpa only [ho,if_true] using hc.1
    exact objectiveRow_absurd h.core.chart (-c.lower) (by linarith only [hb])
      (by simpa only [ClippedReplayLeaf.goal,ho,if_true] using H)
  · have hb : 0<c.lower := by simpa only [ho,Bool.false_eq_true,if_false] using hc.1
    have hB : (0:ℝ)<c.lower := by exact_mod_cast hb
    simp only [ClippedReplayLeaf.goal,ho,Bool.false_eq_true,if_false,asRow_eval,dot_zero,asRow_bound,Rat.cast_neg] at H
    linarith only [H,hB]




private theorem ClippedChartTree.sound {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb} {p : ℝ}
    {a b q : ℚ} {grid : PowerGrid n} {X : Matrix3} (h : ClippedReplayFacts M p a b q grid X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (tree : ClippedChartTree ns nc nb) (checking : tree.check M R=true) : False := by
  induction tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with a | b
    · exact left a both.1
    · exact right b both.2
  | order i =>
    have hr := of_decide_eq_true checking
    have hlt : ((R i).hiM:ℝ)<(R i).loS := by exact_mod_cast hr
    have hin := hR i
    have H := (hin.2.2.1.trans (h.core.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt (h.core.mainPos i))
  | leaf l => exact l.sound h hR (of_decide_eq_true checking)


end HlawkaSchatten.MiddlePrimal

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem smallRow310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} (i : Fin 3)
    (h : (19/500:ℝ)*lpNorm p (pair X i)≤lpNorm p (X i)) :
    (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,dot_pairNorm,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]
  exact sub_nonpos.mpr h


private theorem receiver310Rule.sound_of_norm_compare {p : ℝ} {X : Matrix3} {a b : ℚ}
    (receiver larger minority : Fin 3)
    (h : lpNorm p (X receiver)≤(a:ℝ)*lpNorm p (X larger)+(b:ℝ)*lpNorm p (X minority)) :
    (receiver310Rule a b receiver larger minority).eval (chartPoint p X)≤
      (receiver310Rule a b receiver larger minority).bound := by
  simp only [receiver310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_row,Rat.cast_zero]
  linarith only [h]


private theorem smallRow310Rule.zero_lt_from_cut {p K : ℝ}
    (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
    (hyMax : lpNorm p y≤lpNorm p (x+y+z)) (hzMax : lpNorm p z≤lpNorm p (x+y+z))
    (hCap : lpNorm p (x+y+z)≤(401523/500000)*(lpNorm p x+lpNorm p y+lpNorm p z))
    (hFail : hlawkaDeficit p K x y z<0)
    (cut : SmallRowCutAt p K) :
    (19/500:ℝ)*lpNorm p (y+z)<lpNorm p x := by
  by_contra! h
  exact (not_lt_of_ge (cut x y z hPair hyMax hzMax hCap h).le) hFail

private theorem smallRow310Rule.sound_of_cut {p K : ℝ} {X : Matrix3}
    (hPair : ∀ i,pair X i≠0) (hMaximum : ∀ i,lpNorm p (X i)≤lpNorm p (total X))
    (hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)))
    (hFail : tripleDeficit p K X<0)
    (cut : SmallRowCutAt p K)
    (i : Fin 3) : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  apply smallRow310Rule.sound_of_norm_compare
  have normCompare (x y z : Fin 3 → ℝ) (hPair : y+z≠0)
      (s : x+y+z=total X) (hY : lpNorm p y≤lpNorm p (total X)) (hZ : lpNorm p z≤lpNorm p (total X))
      (hNorm : lpNorm p x+lpNorm p y+lpNorm p z=∑ i,lpNorm p (X i))
      (hDel : hlawkaDeficit p K x y z=tripleDeficit p K X) :
      (19/500:ℝ)*lpNorm p (y+z)≤lpNorm p x :=
    (smallRow310Rule.zero_lt_from_cut x y z hPair
      (by rwa [s]) (by rwa [s]) (by rwa [s,hNorm]) (by rwa [hDel]) cut).le
  have iCases : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases iCases with rfl | rfl | rfl
  · rw [pair0]
    exact normCompare (X 0) (X 1) (X 2) (by simpa only [pair0] using hPair 0)
      (total_eq X).symm (hMaximum 1) (hMaximum 2) (by rw [Fin.sum_univ_three]) rfl
  · rw [pair1]
    exact normCompare (X 1) (X 0) (X 2) (by simpa only [pair1] using hPair 1)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 2) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])
  · rw [pair2]
    exact normCompare (X 2) (X 0) (X 1) (by simpa only [pair2] using hPair 2)
      (by rw [total_eq]; abel) (hMaximum 0) (hMaximum 1) (by rw [Fin.sum_univ_three]; ring)
      (by simp [tripleDeficit,hlawkaDeficit,add_comm,add_left_comm,add_assoc])


end HlawkaSchatten.MiddlePrimal

end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


/-- The base cap follows from the checked triangular vertices for every ordered chart. -/
private theorem chartFacts_of_triangle_cap {θ : ChartParameters} {a : ℚ} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {data : Fin 6 → VertexPowerData}
    (ha : (1:ℝ)≤a) (hp : (a:ℝ)≤p) (hk : (1:ℝ)<θ.k) (hd : (0:ℝ)<θ.d)
    (hA : (θ.A:ℝ)<3) (check : ClippedCapPowers.Valid data (fullTriangleCap θ) a)
    (chart : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) X o s) :
    ChartFacts θ p X o s := by
  have hp₁ := ha.trans hp
  have ranges : (tailRatioRanges 1).Contains X o s := by
    intro i
    have H := chart.ordered i
    simpa only [tailRatioRanges,Rat.cast_one,Rat.cast_zero,zero_mul,one_mul] using
      And.intro (H.1.trans H.2.1) (And.intro H.2.2 (And.intro H.1 (H.2.1.trans H.2.2)))
  refine ⟨hp₁,by exact_mod_cast hA.le,chart,?_⟩
  intro i
  have hM := (mul_pos hd (raw_pair_positive hp₁ hk hA X chart.raw i)).trans_le (chart.main i)
  have H := clipped_cap_row_sound check ha hp chart ranges i rfl hM
  simp only [fullTriangleCap,capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,
    dot_signedPair,Rat.cast_ofNat,Rat.cast_one,one_mul,Rat.cast_zero] at H
  linarith only [H]

private theorem chartFacts_of_triangle_powers {θ : ChartParameters} {a p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 1≤a) (hp : a≤p) (hk : (1:ℝ)<θ.k) (hd : (0:ℝ)<θ.d)
    (hA : (θ.A:ℝ)<3) (h2₀ : (0:ℝ)≤1+(θ.firstTail:ℝ))
    (h3₀ : (0:ℝ)≤1+(θ.firstTail:ℝ)+(θ.secondTail:ℝ))
    (h2 : (2:ℝ)≤(1+(θ.firstTail:ℝ))^a)
    (h3 : (3:ℝ)≤(1+(θ.firstTail:ℝ)+(θ.secondTail:ℝ))^a)
    (chart : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ) X o s) :
    ChartFacts θ p X o s := by
  have ha₀ : 0<a := zero_lt_one.trans_le ha
  have n100 : lpNorm a (![1,0,0] : Fin 3 → ℝ)=1 := by
    norm_num [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow ha₀.ne',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have n110 : lpNorm a (![1,1,0] : Fin 3 → ℝ)=(2:ℝ)^(1/a:ℝ) := by
    norm_num [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow ha₀.ne',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have n111 : lpNorm a (![1,1,1] : Fin 3 → ℝ)=(3:ℝ)^(1/a:ℝ) := by
    norm_num [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow ha₀.ne',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have h00 : BelowPairCap a 1 θ.firstTail θ.secondTail 0 0 := by
    simp [BelowPairCap,n100]
  have h10 : BelowPairCap a 1 θ.firstTail θ.secondTail 1 0 := by
    have H := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) h2 (one_div_nonneg.mpr ha₀.le)
    rw [one_div,Real.rpow_rpow_inv h2₀ ha₀.ne'] at H
    simpa [BelowPairCap,n110,one_div] using H
  have h11 : BelowPairCap a 1 θ.firstTail θ.secondTail 1 1 := by
    have H := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤3) h3 (one_div_nonneg.mpr ha₀.le)
    rw [one_div,Real.rpow_rpow_inv h3₀ ha₀.ne'] at H
    simpa [BelowPairCap,n111,one_div] using H
  have hp₁ := ha.trans hp
  refine ⟨hp₁,by exact_mod_cast hA.le,chart,?_⟩
  intro i
  have hM := (mul_pos hd (raw_pair_positive hp₁ hk hA X chart.raw i)).trans_le (chart.main i)
  have hOrd := chart.ordered i
  have cap := chart_clipped_rectangle_cap (l:=0) (u:=1) (l':=0) (u':=1)
    ha hp (by simpa using And.intro h00 h10)
    (fun _ => by simpa using And.intro h00 h11)
    (fun _ => by simpa using And.intro h11 h11) chart i hM
    (by simpa using hOrd.1.trans hOrd.2.1) (by simpa using hOrd.2.2)
    (by simpa using hOrd.1) (by simpa using hOrd.2.1.trans hOrd.2.2)
  simpa using cap

private theorem ordered_chart_small_row_bank {p K : ℝ} {θ : ChartParameters} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : ChartFacts θ p X o s) (hk : (1:ℝ)<θ.k) (hd : (0:ℝ)<θ.d)
    (hA : (θ.A:ℝ)≤3*(401523/500000)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) :
    (∀ i,0<signedPair X s i (o i 0)) ∧
    ∀ i,(smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound := by
  have hp := zero_lt_one.trans_le chart.pOne
  have hBelow : (θ.A:ℝ)<3 := hA.trans_lt (by norm_num)
  have hPairNorm (i : Fin 3) : 0<lpNorm p (pair X i) :=
    raw_pair_positive chart.pOne hk hBelow X chart.chart.raw i
  have hPair (i : Fin 3) : pair X i≠0 := by
    intro zero
    have H := hPairNorm i
    rw [zero,lpNorm_zero hp] at H
    exact (lt_irrefl 0) H
  have hCap : lpNorm p (total X)≤(401523/500000)*(∑ i,lpNorm p (X i)) := by
    rw [chart.chart.raw.sum]
    exact chart.chart.raw.total_cap.trans (by linarith only [hA])
  exact ⟨fun i => (mul_pos hd (hPairNorm i)).trans_le (chart.chart.main i),
    smallRow310Rule.sound_of_cut hPair chart.chart.raw.row_total hCap failure cut⟩


end HlawkaSchatten.MiddlePrimal

end

open HlawkaSchatten.MiddlePrimal



attribute [-simp] HlawkaSchatten.DiagonalConstruction.lpNorm_neg
attribute [-simp] HlawkaSchatten.DiagonalConstruction.lpNorm_zero
attribute [-simp] HlawkaSchatten.MiddlePrimal.asRow_bound
attribute [-simp] HlawkaSchatten.MiddlePrimal.asRow_eval
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_add
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_coord
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_mul_const
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_neg
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_pairCoord
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_pairNorm
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_row
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_signedPair
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_sub
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_total
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_totalNorm
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_unit
attribute [-simp] HlawkaSchatten.MiddlePrimal.dot_zero
attribute [-simp] HlawkaSchatten.Threshold.tailPermutation_succ
attribute [-simp] HlawkaSchatten.Threshold.tailPermutation_zero

theorem solution : Hlawka310ClippedReplay.Facts where
  clippedTreeSound := @HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound
  startContains := @HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains
  chartTrianglePowers := @HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers
  dotZero := @HlawkaSchatten.MiddlePrimal.dot_zero
  orderedSmallRows := @HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank
  rationalPowerLower := @HlawkaSchatten.Threshold.rational_rpow_lower

#print axioms solution
