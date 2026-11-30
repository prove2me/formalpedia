-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_019
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:34:15.432426+00:00
-- url     : https://prove2.me/submissions/22199629-5f32-4f59-adc6-5d1f2df40b70

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

set_option Elab.async false

section
namespace HlawkaTwoPlusTwo

open Filter Set
open scoped Topology

noncomputable def signedPower (r x : ℝ) : ℝ := if 0 ≤ x then x^r else -(-x)^r

theorem signedPower_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    signedPower r x = -(-x)^r := by
  by_cases h : x = 0
  · subst x
    simp [signedPower,Real.zero_rpow hr.ne']
  · simp [signedPower,(lt_of_le_of_ne hx h).not_ge]

/-- Convexity orders equal-length power increments. -/
theorem translated_power_difference {r c x y : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c+x)^r-x^r ≤ (c+y)^r-y^r := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  let a := (y-x)/(c+y-x)
  let b := c/(c+y-x)
  have hd : 0<c+y-x := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0≤b := div_nonneg hc hd.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hleft : a*x+b*(c+y)=c+x := by dsimp only [a,b]; field_simp; ring
  have hright : b*x+a*(c+y)=y := by dsimp only [a,b]; field_simp; ring
  have hy : 0 ≤ c+y := add_nonneg hc (hx.trans h.le)
  have h₁ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) ha hb hab
  have h₂ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) hb ha (by linarith only [hab])
  simp only [smul_eq_mul,hleft,hright] at h₁ h₂
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ ↦ z*x^r) hab,
    congrArg (fun z : ℝ ↦ z*(c+y)^r) hab]

theorem power_superadditive {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r+y^r ≤ (x+y)^r := by
  have h := translated_power_difference (r:=r) (c:=x) (x:=0) (y:=y) hr hx le_rfl hy
  simp only [add_zero,Real.zero_rpow (zero_lt_one.trans_le hr).ne',sub_zero] at h
  linarith only [h]

private theorem mixed_bound {r u v upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hv : 0≤v) (hSmall : v≤1-u)
    (hm : 0≤lower) (hLU : lower≤upper) :
    upper*(u-v)^r-lower*(1-u-v)^r ≤ upper*u^r-lower*(1-u)^r := by
  have h := translated_power_difference (r:=r) (c:=2*u-1) (x:=1-u-v) (y:=1-u)
    hr (by linarith) (by linarith) (by linarith)
  have h₁ : 2*u-1+(1-u-v)=u-v := by ring
  have h₂ : 2*u-1+(1-u)=u := by ring
  rw [h₁,h₂] at h
  have hp := Real.rpow_le_rpow (show 0≤u-v by linarith) (sub_le_self u hv)
    (zero_le_one.trans hr)
  nlinarith only [mul_le_mul_of_nonneg_left h hm,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hLU)]

/-- Bounds the two non-diagonal terms in the derivative as the first
coordinate moves toward the upper edge of a 2+2 sign square. -/
theorem inward_power_bound {r u v b c upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c)
    (hbU : b≤upper) (hcU : c≤upper) :
    b*signedPower r (u-v)+c*signedPower r (u+v-1) ≤ upper*u^r-lower*(1-u)^r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hU : 0≤upper := hL.trans (hbL.trans hbU)
  by_cases hlo : v≤1-u
  · have hpos : 0≤u-v := by linarith
    have hneg : u+v-1≤0 := by linarith
    rw [signedPower,if_pos hpos,signedPower_of_nonpos hr₀ hneg]
    have heq : -(u+v-1)=1-u-v := by ring
    rw [heq]
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg hpos r)
    have H₂ := mul_le_mul_of_nonneg_right hcL (Real.rpow_nonneg (sub_nonneg.mpr hlo) r)
    linarith only [H₁,H₂,mixed_bound hr hu hv hlo hL (hbL.trans hbU)]
  by_cases hhi : u≤v
  · have hpos : 0≤u+v-1 := by linarith
    have hneg : u-v≤0 := by linarith
    rw [signedPower_of_nonpos hr₀ hneg,signedPower,if_pos hpos]
    have heq : -(u-v)=1-u-(1-v) := by ring
    have heq' : u+v-1=u-(1-v) := by ring
    rw [heq,heq']
    have H₁ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg (heq' ▸ hpos) r)
    have H₂ := mul_le_mul_of_nonneg_right hbL
      (Real.rpow_nonneg (show 0≤1-u-(1-v) by linarith) r)
    have H := mixed_bound hr hu (sub_nonneg.mpr hv₁) (show 1-v≤1-u by linarith) hL (hbL.trans hbU)
    linarith only [H₁,H₂,H]
  · have h₁ : 0≤u-v := by linarith
    have h₂ : 0≤u+v-1 := by linarith
    simp only [signedPower,if_pos h₁,if_pos h₂]
    have heq : (u-v)+(u+v-1)=2*u-1 := by ring
    have hA := power_superadditive hr h₁ h₂
    rw [heq] at hA
    have hB := power_superadditive (r:=r) (x:=2*u-1) (y:=1-u) hr (by linarith) (by linarith)
    rw [show (2*u-1)+(1-u)=u by ring] at hB
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg h₁ r)
    have H₂ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg h₂ r)
    have H₃ := mul_le_mul_of_nonneg_right (hbL.trans hbU)
      (Real.rpow_nonneg (sub_nonneg.mpr hu₁) r)
    nlinarith only [H₁,H₂,H₃,mul_le_mul_of_nonneg_left hA hU,mul_le_mul_of_nonneg_left hB hU]


private theorem abs_power_derivative (x : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t|^p) (p*signedPower (p-1) x) x := by
  have hPos (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    calc
      _ = t^(p-2)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht, show p-2+1=p-1 by ring]
  have hEq : |x|^(p-2)*x = signedPower (p-1) x := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg,signedPower_of_nonpos (by linarith) hneg.le, ← hPos (-x) (neg_pos.mpr hneg)]
      ring
    · subst x
      simp [signedPower,Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [abs_of_pos hpos,signedPower,if_pos hpos.le,hPos x hpos]
  convert hasDerivAt_abs_rpow x (by linarith : 1<p) using 1
  rw [mul_assoc,hEq]

noncomputable def sectionDefect (p da db b c u v : ℝ) : ℝ :=
  da*|u|^p+db*|1-u|^p-b*|u-v|^p-c*|u+v-1|^p

private theorem section_derivative (p da db b c u v : ℝ) (hp : 2 < p) :
    HasDerivAt (fun t ↦ sectionDefect p da db b c t v)
      (p*(da*signedPower (p-1) u-db*signedPower (p-1) (1-u)
        -b*signedPower (p-1) (u-v)-c*signedPower (p-1) (u+v-1))) u := by
  have h₁ := abs_power_derivative u hp
  have h₂ := (abs_power_derivative (1-u) hp).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
  have h₃ := (abs_power_derivative (u-v) hp).comp u ((hasDerivAt_id u).sub (hasDerivAt_const u v))
  have h₄ := (abs_power_derivative (u+v-1) hp).comp u
    (((hasDerivAt_id u).add (hasDerivAt_const u v)).sub (hasDerivAt_const u (1:ℝ)))
  convert (((h₁.const_mul da).add (h₂.const_mul db)).sub (h₃.const_mul b)).sub (h₄.const_mul c) using 1 <;>
    first | rfl | ring

theorem section_monotone_upper {p da db b c lower upper τ v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hdb : lower≤db)
    (gate : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have derivAt t := section_derivative p da db b c t v hp
  have hτpos : 0<τ := by linarith
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (derivAt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (derivAt _).hasDerivWithinAt)
  intro u hu
  have huMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hupos : 0<u := hτpos.trans_le huMem.1
  have hOdds : (1-u)/u≤(1-τ)/τ := (div_le_div_iff₀ hupos hτpos).2 (by nlinarith only [huMem.1])
  have hPow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hOdds (by linarith : 0≤p-1)
  have hOrder := (mul_le_mul_of_nonneg_left hPow (sub_nonneg.mpr hdb)).trans gate
  have hScale := mul_le_mul_of_nonneg_right hOrder (Real.rpow_nonneg hupos.le (p-1))
  rw [mul_assoc, ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hupos.le,
    div_mul_cancel₀ _ hupos.ne'] at hScale
  have hB := inward_power_bound (show 1≤p-1 by linarith) (hτ.trans huMem.1) huMem.2 hv hv₁ hL hbL hcL hbU hcU
  rw [show signedPower (p-1) u=u^(p-1) by simp [signedPower,hupos.le],
    show signedPower (p-1) (1-u)=(1-u)^(p-1) by simp [signedPower,sub_nonneg.mpr huMem.2]]
  apply mul_nonneg (by linarith : 0≤p)
  nlinarith only [hB,hScale]

private theorem section_reflect (p da db b c u v : ℝ) :
    sectionDefect p da db b c (1-u) v = sectionDefect p db da c b u v := by
  unfold sectionDefect
  rw [show 1-(1-u)=u by ring, show 1-u-v=-(u+v-1) by ring,
    show 1-u+v-1=-(u-v) by ring, abs_neg, abs_neg]
  ring

/-- Clamp each coordinate to the symmetric interval of possible minimizers. -/
def centralClamp (τ u : ℝ) : ℝ := max (1-τ) (min τ u)

theorem section_centralClamp {p da db b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db)
    (gateHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateLo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper) :
    sectionDefect p da db b c (centralClamp τ u) v ≤ sectionDefect p da db b c u v := by
  have hRange : 1-τ ≤ τ := by linarith
  by_cases hHi : τ ≤ u
  · rw [centralClamp, min_eq_left hHi, max_eq_right hRange]
    exact section_monotone_upper hp hτ hv hv₁ hL hbL hcL hbU hcU hdb gateHi
      ⟨le_rfl,hτ₁⟩ ⟨hHi,hu₁⟩ hHi
  by_cases hLo : u ≤ 1-τ
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_left hLo]
    have hMono := section_monotone_upper hp hτ hv hv₁ hL hcL hbL hcU hbU hda gateLo
    have hRefl := hMono ⟨le_rfl,hτ₁⟩ (b := 1-u) ⟨by linarith,by linarith⟩ (by linarith)
    change sectionDefect p db da c b τ v ≤ sectionDefect p db da c b (1-u) v at hRefl
    rw [← section_reflect p da db b c τ v, ← section_reflect p da db b c (1-u) v,
      show 1-(1-u)=u by ring] at hRefl
    exact hRefl
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_right (le_of_not_ge hLo)]

noncomputable def squareDefect (p da db dc dd a b c u v : ℝ) : ℝ :=
  sectionDefect p da db b c u v + dc*|v|^p+dd*|1-v|^p-a

private theorem square_swap (p da db dc dd a b c u v : ℝ) :
    squareDefect p da db dc dd a b c u v = squareDefect p dc dd da db a b c v u := by
  unfold squareDefect sectionDefect
  rw [abs_sub_comm u v, show u+v-1=v+u-1 by ring]
  ring

theorem square_centralClamp {p da db dc dd a b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db) (hdc : lower≤dc) (hdd : lower≤dd)
    (gateUHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateULo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper)
    (gateVHi : (dd-lower)*((1-τ)/τ)^(p-1)≤dc-upper)
    (gateVLo : (dc-lower)*((1-τ)/τ)^(p-1)≤dd-upper) :
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) ≤
      squareDefect p da db dc dd a b c u v := by
  have hU := section_centralClamp hp hτ hτ₁ hu hu₁ hv hv₁ hL hbL hcL hbU hcU hda hdb gateUHi gateULo
  have hclLo : 0≤centralClamp τ u := (sub_nonneg.mpr hτ₁).trans (le_max_left _ _)
  have hclHi : centralClamp τ u≤1 := max_le (by linarith) ((min_le_left _ _).trans hτ₁)
  have hV := section_centralClamp hp hτ hτ₁ hv hv₁ hclLo hclHi hL hbL hcL hbU hcU hdc hdd gateVHi gateVLo
  calc
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) =
        squareDefect p dc dd da db a b c (centralClamp τ v) (centralClamp τ u) := square_swap ..
    _ ≤ squareDefect p dc dd da db a b c v (centralClamp τ u) := by unfold squareDefect; linarith only [hV]
    _ = squareDefect p da db dc dd a b c (centralClamp τ u) v := square_swap ..
    _ ≤ squareDefect p da db dc dd a b c u v := by unfold squareDefect; linarith only [hU]


/-- A triple forward difference of the power function on nonnegative arguments. -/
theorem triple_power_difference {p x y z : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    (x+y)^p+(x+z)^p+(y+z)^p ≤ (x+y+z)^p+x^p+y^p+z^p := by
  rcases hp.eq_or_lt with h | hp
  · rw [← h]
    simp only [Real.rpow_two]
    ring_nf
    exact le_rfl
  let F (t : ℝ) := |x+y+t|^p-|x+t|^p-|y+t|^p+|t|^p
  have derivativeAt t : HasDerivAt F (p*(signedPower (p-1) (x+y+t) -
      signedPower (p-1) (x+t) - signedPower (p-1) (y+t) + signedPower (p-1) t)) t := by
    have ha := (abs_power_derivative (x+y+t) hp).comp t
      ((hasDerivAt_const t (x+y)).add (hasDerivAt_id t))
    have hb := (abs_power_derivative (x+t) hp).comp t
      ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have hc := (abs_power_derivative (y+t) hp).comp t
      ((hasDerivAt_const t y).add (hasDerivAt_id t))
    convert ((ha.sub hb).sub hc).add (abs_power_derivative t hp) using 1 <;> first | rfl | ring
  have monotone : MonotoneOn F (Set.Icc 0 z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun _ _ ↦ (derivativeAt _).continuousAt.continuousWithinAt)
      (fun _ _ ↦ (derivativeAt _).hasDerivWithinAt)
    intro t ht
    have ht₀ : 0≤t := (interior_subset ht).1
    have inc := translated_power_difference (r := p-1) (c := x) (x := t) (y := y+t)
      (by linarith) hx ht₀ (by linarith)
    simp only [signedPower, if_pos (by positivity : 0≤x+y+t), if_pos (by positivity : 0≤x+t),
      if_pos (by positivity : 0≤y+t), if_pos ht₀]
    apply mul_nonneg (by linarith)
    rw [show x+(y+t)=x+y+t by ring] at inc
    linarith only [inc]
  have hF : F 0 ≤ F z := monotone ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  dsimp only [F] at hF
  simp only [add_zero, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz,
    abs_of_nonneg (by positivity : 0≤x+y), abs_of_nonneg (by positivity : 0≤x+y+z),
    abs_of_nonneg (by positivity : 0≤x+z), abs_of_nonneg (by positivity : 0≤y+z),
    abs_zero, Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

theorem singleton_power_domination {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hs : x+y+z=1)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    a*(1-x)^p+b*(1-y)^p+c*(1-z)^p ≤ d+e*x^p+f*y^p+g*z^p := by
  have diff := triple_power_difference hp hx hy hz
  rw [hs, Real.one_rpow, show x+y=1-z by linarith,
    show x+z=1-y by linarith, show y+z=1-x by linarith] at diff
  have upper := mul_le_mul_of_nonneg_left diff hcap
  have pq (t : ℝ) (ht : 0≤t) := Real.rpow_nonneg ht p
  have a' := mul_le_mul_of_nonneg_right ha (pq (1-x) (by linarith))
  have b' := mul_le_mul_of_nonneg_right hb (pq (1-y) (by linarith))
  have c' := mul_le_mul_of_nonneg_right hc (pq (1-z) (by linarith))
  have e' := mul_le_mul_of_nonneg_right he (pq x hx)
  have f' := mul_le_mul_of_nonneg_right hf (pq y hy)
  have g' := mul_le_mul_of_nonneg_right hg (pq z hz)
  linarith only [upper,a',b',c',hd,e',f',g']


private theorem normalized_power {p s x : ℝ} (hs : 0<s) :
    |x|^p=s^p*|x/s|^p := by
  calc
    |x|^p = |s*(x/s)|^p := by rw [mul_div_cancel₀ _ hs.ne']
    _ = s^p*|x/s|^p := by rw [abs_mul,abs_of_pos hs,Real.mul_rpow hs.le (abs_nonneg _)]

theorem singleton_scaled {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    let s := x+y+z
    a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p := by
  dsimp only
  let s := x+y+z
  change a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p
  rcases (show 0≤s by dsimp [s]; positivity).eq_or_lt with h | hs
  · have hsum : x+y+z=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    simp [h₁,h₂,h₃,s,Real.zero_rpow (by linarith : p≠0)]
  have hs₀ : 0≤s^p := Real.rpow_nonneg hs.le _
  have hsum : x/s+y/s+z/s=1 := by rw [← add_div,← add_div]; exact div_self hs.ne'
  have h := singleton_power_domination hp (div_nonneg hx hs.le) (div_nonneg hy hs.le)
    (div_nonneg hz hs.le) hsum hcap ha hb hc hd he hf hg
  rw [normalized_power (x := s-x) hs, normalized_power (x := s-y) hs,
    normalized_power (x := s-z) hs, normalized_power (x := s) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs, normalized_power (x := z) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow,abs_of_nonneg (div_nonneg hx hs.le),
    abs_of_nonneg (div_nonneg hy hs.le),abs_of_nonneg (div_nonneg hz hs.le),
    abs_of_nonneg (show 0≤1-x/s by linarith [div_nonneg hy hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-y/s by linarith [div_nonneg hx hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-z/s by linarith [div_nonneg hx hs.le,div_nonneg hy hs.le])]
  nlinarith only [mul_le_mul_of_nonneg_left h hs₀]

theorem pair_scaled {p x y z v a b c d e f g : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hv : 0≤v) (hsum : x+y=z+v)
    (square : ∀ u t : ℝ, 0≤u → u≤1 → 0≤t → t≤1 →
      0≤squareDefect p d e f g a b c u t) :
    a*|x+y|^p+b*|x-z|^p+c*|x-v|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|v|^p := by
  let s := x+y
  change a*|s|^p+b*|x-z|^p+c*|x-v|^p ≤ _
  rcases (show 0≤s by exact add_nonneg hx hy).eq_or_lt with h | hs
  · have hxy : x+y=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    have h₄ : v=0 := by linarith
    simp [h₁,h₂,h₃,h₄,s,Real.zero_rpow (by linarith : p≠0)]
  have hxy : x/s+y/s=1 := by rw [← add_div]; exact div_self hs.ne'
  have hzv : z/s+v/s=1 := by rw [← add_div,← hsum]; exact div_self hs.ne'
  have h := square (x/s) (z/s) (div_nonneg hx hs.le) (by linarith [div_nonneg hy hs.le])
    (div_nonneg hz hs.le) (by linarith [div_nonneg hv hs.le])
  unfold squareDefect sectionDefect at h
  rw [show 1-x/s=y/s by linarith, show 1-z/s=v/s by linarith,
    show x/s+z/s-1=x/s-v/s by linarith] at h
  rw [normalized_power (x := s) hs, normalized_power (x := x-z) hs, normalized_power (x := x-v) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs,
    normalized_power (x := z) hs, normalized_power (x := v) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow]
  have hScaled := mul_nonneg (Real.rpow_nonneg hs.le p) h
  nlinarith only [hScaled]


theorem zero_sum_power_domination {p a b c d e f g cap : ℝ} (hp : 2≤p)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g)
    (ab : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d e f g a b c u v)
    (ac : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d f e g b a c u v)
    (ad : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d g e f c a b u v)
    {x₀ x₁ x₂ x₃ : ℝ} (hsum : x₀+x₁+x₂+x₃=0) :
    a*|x₀+x₁|^p+b*|x₀+x₂|^p+c*|x₀+x₃|^p ≤ d*|x₀|^p+e*|x₁|^p+f*|x₂|^p+g*|x₃|^p := by
  have pos (x y z t : ℝ) (hs : x+y+z+t=0) (hx : 0≤x) :
      a*|x+y|^p+b*|x+z|^p+c*|x+t|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|t|^p := by
    by_cases hy : 0≤y <;> by_cases hz : 0≤z <;> by_cases ht : 0≤t
    · have h₁ : x=0 := by linarith
      have h₂ : y=0 := by linarith
      have h₃ : z=0 := by linarith
      have h₄ : t=0 := by linarith
      simp [h₁,h₂,h₃,h₄,Real.zero_rpow (by linarith : p≠0)]
    · have h := singleton_scaled hp hx hy hz hcap hc hb ha hg hd he hf
      dsimp only at h
      rw [show x+y+z-x=-(x+t) by linarith only [hs], show x+y+z-y=x+z by ring,
        show x+y+z-z=x+y by ring, show x+y+z= -t by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp hx hy ht hcap hb hc ha hf hd he hg
      dsimp only at h
      rw [show x+y+t-x=-(x+z) by linarith only [hs], show x+y+t-y=x+t by ring,
        show x+y+t-t=x+y by ring, show x+y+t= -z by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hy (show 0≤-z by linarith) (show 0≤-t by linarith)
        (show x+y= -z+(-t) by linarith only [hs]) ab
      simpa only [sub_neg_eq_add,abs_neg] using h
    · have h := singleton_scaled hp hx hz ht hcap ha hc hb he hd hf hg
      dsimp only at h
      rw [show x+z+t-x=-(x+y) by linarith only [hs], show x+z+t-z=x+t by ring,
        show x+z+t-t=x+z by ring, show x+z+t= -y by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hz (show 0≤-y by linarith) (show 0≤-t by linarith)
        (show x+z= -y+(-t) by linarith only [hs]) ac
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx ht (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show x+t= -y+(-z) by linarith only [hs]) ad
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show 0≤-t by linarith) hcap ha hb hc hd he hf hg
      dsimp only at h
      rw [show -y+(-z)+(-t)=x by linarith only [hs]] at h
      simpa only [sub_neg_eq_add,abs_neg] using h
  by_cases hx₀ : 0≤x₀
  · exact pos x₀ x₁ x₂ x₃ hsum hx₀
  · have h := pos (-x₀) (-x₁) (-x₂) (-x₃) (by linarith only [hsum]) (by linarith)
    simpa only [← neg_add,abs_neg] using h


private theorem signedPower_le_one {r x : ℝ} (hr : 0<r) (hx : x≤1) : signedPower r x≤1 := by
  by_cases h : 0≤x
  · rw [signedPower,if_pos h,← Real.one_rpow r]
    exact Real.rpow_le_rpow h hx hr.le
  · rw [signedPower_of_nonpos hr (le_of_not_ge h)]
    have := Real.rpow_nonneg (show 0≤-x by linarith) r
    linarith

/-- A large diagonal coefficient forces its coordinate to be small. -/
theorem section_monotone_of_large_diagonal {p da db b c τ v : ℝ} (hp : 2<p)
    (hτ : 0≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hda : 0≤da) (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c)
    (gate : db+b+c≤da*τ^(p-1)) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have dt t := section_derivative p da db b c t v hp
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (dt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (dt _).hasDerivWithinAt)
  intro u hu
  have hMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hr : 0<p-1 := by linarith
  have hPos : 0≤u := hτ.trans hMem.1
  have hPower := Real.rpow_le_rpow hτ hMem.1 hr.le
  have hLeft := gate.trans (mul_le_mul_of_nonneg_left hPower hda)
  have hR1 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show 1-u≤1 by linarith)) hdb
  have hR2 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u-v≤1 by linarith [hMem.2])) hb
  have hR3 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u+v-1≤1 by linarith [hMem.2])) hc
  rw [signedPower,if_pos hPos]
  apply mul_nonneg (by linarith : 0≤p)
  linarith only [hLeft,hR1,hR2,hR3]

theorem sparse_weight_clamp {p w db b c τ u v : ℝ} (hp : 2<p) (hw : 0<w)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c) (gate : db+b+c≤(τ/w)^(p-1)) :
    sectionDefect p (w^(1-p)) db b c (min τ u) v ≤ sectionDefect p (w^(1-p)) db b c u v := by
  rcases le_total u τ with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    have prod : (τ/w)^(p-1)=w^(1-p)*τ^(p-1) := by
      rw [Real.div_rpow hτ hw.le,show 1-p=-(p-1) by ring,Real.rpow_neg hw.le,div_eq_mul_inv,mul_comm]
    rw [prod] at gate
    exact section_monotone_of_large_diagonal hp hτ hv hv₁ (Real.rpow_nonneg hw.le _) hdb hb hc gate
      ⟨le_rfl,hτ₁⟩ ⟨h,hu₁⟩ h


private theorem signedPower_factor {r x : ℝ} (hr : 1<r) :
    signedPower r x=x*|x|^(r-1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos (by linarith) h.le,abs_of_neg h,
      show (-x)^r=(-x)^(1:ℝ)*(-x)^(r-1) by rw [← Real.rpow_add (neg_pos.mpr h)]; congr 1; ring,
      Real.rpow_one]
    ring
  · simp [h,signedPower,Real.zero_rpow (by linarith : r≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add h]; congr 1; ring,
      Real.rpow_one]

theorem signedPower_derivative {r x : ℝ} (hr : 1<r) :
    HasDerivAt (signedPower r) (r*|x|^(r-1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have d := ((Real.hasDerivAt_rpow_const (p := r) (x := -x)
      (Or.inl (neg_ne_zero.mpr h.ne))).comp x (hasDerivAt_id x).neg).neg
    have near : ∀ᶠ y in 𝓝 x, y<0 := isOpen_Iio.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ -(-y)^r) := by
      filter_upwards [near] with y hy
      exact signedPower_of_nonpos (by linarith) hy.le
    rw [abs_of_neg h]
    convert d.congr_of_eventuallyEq same using 1 <;> first | rfl | simp
  · subst x
    have rpos : 0<r-1 := by linarith
    have cont : Continuous (fun y : ℝ ↦ |y|^(r-1)) := continuous_abs.rpow_const (fun _ ↦ Or.inr rpos.le)
    have limit : Tendsto (fun y : ℝ ↦ |y|^(r-1)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      have at_zero := (cont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
      simpa only [ContinuousWithinAt,abs_zero,Real.zero_rpow rpos.ne'] using at_zero
    rw [abs_zero,Real.zero_rpow rpos.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≠0 := hy
    simp [signedPower_factor hr,smul_eq_mul,hy']
  · have d := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl h.ne')
    have near : ∀ᶠ y in 𝓝 x, 0<y := isOpen_Ioi.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ y^r) := by
      filter_upwards [near] with y hy
      simp [signedPower,hy.le]
    rw [abs_of_pos h]
    exact d.congr_of_eventuallyEq same


/-- The perspective of the power function along a line in mass and value. -/
noncomputable def powPerspective (p a b x v t : ℝ) : ℝ :=
  (a+b*t)*|(x+v*t)/(a+b*t)|^p

noncomputable def powPerspectiveDeriv (p a b x v t : ℝ) : ℝ :=
  b*|(x+v*t)/(a+b*t)|^p +
    p*(v*a-b*x)/(a+b*t)*signedPower (p-1) ((x+v*t)/(a+b*t))

private theorem affine_derivative (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  convert ((hasDerivAt_id t).const_mul b).const_add a using 1 <;> first | rfl | simp

private theorem affine_quotient_derivative (a b x v t : ℝ) (h : a+b*t≠0) :
    HasDerivAt (fun s : ℝ ↦ (x+v*s)/(a+b*s)) ((v*a-b*x)/(a+b*t)^2) t := by
  convert (affine_derivative x v t).div (affine_derivative a b t) h using 1 <;> first | rfl | ring

theorem powPerspective_hasDerivAt (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspective p a b x v) (powPerspectiveDeriv p a b x v t) t := by
  let y := (x+v*t)/(a+b*t)
  have d := (affine_derivative a b t).mul
    ((abs_power_derivative y hp).comp t (affine_quotient_derivative a b x v t hm.ne'))
  convert d using 1 <;> try rfl
  dsimp [powPerspectiveDeriv,y]
  field_simp [hm.ne']

theorem powPerspective_hasDerivAt2 (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspectiveDeriv p a b x v)
      (p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3) t := by
  let y := (x+v*t)/(a+b*t)
  have quotient := affine_quotient_derivative a b x v t hm.ne'
  have one := ((abs_power_derivative y hp).comp t quotient).const_mul b
  have inner := ((hasDerivAt_const t (p*(v*a-b*x))).div (affine_derivative a b t) hm.ne')
  have two := inner.mul ((signedPower_derivative (x := y) (r := p-1) (by linarith)).comp t quotient)
  convert one.add two using 1 <;> try rfl
  dsimp [y]
  rw [show p-1-1=p-2 by ring]
  field_simp [hm.ne']
  ring


theorem powPerspective_tangent {p a b x v s : ℝ} (hp : 2<p) (hs : 0≤s)
    (hm : ∀ t ∈ Icc 0 s, 0<a+b*t) :
    powPerspective p a b x v 0+s*powPerspectiveDeriv p a b x v 0≤powPerspective p a b x v s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let F := powPerspective p a b x v
  let D := powPerspectiveDeriv p a b x v
  let DD (t : ℝ) := p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3
  have d t ht : HasDerivAt F (D t) t := powPerspective_hasDerivAt p a b x v t hp (hm t ht)
  have dd t ht : HasDerivAt D (DD t) t := powPerspective_hasDerivAt2 p a b x v t hp (hm t ht)
  have cv : ConvexOn ℝ (Icc 0 s) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 s) (fun t ht ↦ (d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [DD]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)) (pow_nonneg (hm t (interior_subset ht)).le _))
  have slope := cv.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h (d 0 ⟨le_rfl,hs⟩)
  rw [slope_def_field,sub_zero] at slope
  have scaled := (le_div_iff₀ h).mp slope
  change F 0+s*D 0≤F s
  linarith only [scaled]


theorem signedPower_mul_self {r x : ℝ} (hr : 0<r) : signedPower r x*x=|x|^(r+1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos hr h.le,abs_of_neg h,Real.rpow_add (neg_pos.mpr h),Real.rpow_one]
    ring
  · simp [h,Real.zero_rpow (by linarith : r+1≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,Real.rpow_add h,Real.rpow_one]

theorem zero_strip_first_variation {p u b F y c : ℝ} (hp : 2<p) (hu : 0<u) :
    powPerspectiveDeriv p u (-u) F (-c*y) 0 -
      powPerspectiveDeriv p u (b-u) F ((1-c)*y) 0 =
    (p-1)*b*|F/u|^p-p*y*signedPower (p-1) (F/u) := by
  have moment := signedPower_mul_self (x := F/u) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  unfold powPerspectiveDeriv
  simp only [mul_zero,add_zero]
  rw [← moment]
  field_simp [hu.ne']
  ring


theorem signedPower_strong_monotone {r x y : ℝ} (hr : 1≤r) (hxy : x≤y) :
    (2:ℝ)^(1-r)*(y-x)^r≤signedPower r y-signedPower r x := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have hc : (2:ℝ)^(1-r)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hdiff := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hgap r)
  rw [one_mul] at hdiff
  by_cases hx : 0≤x
  · simp only [signedPower,if_pos hx,if_pos (hx.trans hxy)]
    have h := power_superadditive hr hx hgap
    rw [show x+(y-x)=y by ring] at h
    linarith only [h,hdiff]
  by_cases hy : y≤0
  · rw [signedPower_of_nonpos hr₀ hy,signedPower_of_nonpos hr₀ (hxy.trans hy)]
    have h := power_superadditive hr (neg_nonneg.mpr hy) hgap
    rw [show -y+(y-x)= -x by ring] at h
    linarith only [h,hdiff]
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    have hy' := (le_of_not_ge hy : 0≤y)
    have convex := (convexOn_rpow hr).2 (show -x∈Ici 0 from hx') (show y∈Ici 0 from hy')
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at convex
    rw [show (1/2:ℝ)* -x+1/2*y=(y-x)/2 by ring,Real.div_rpow hgap (by norm_num)] at convex
    have scale : (2:ℝ)^(1-r)=2/(2:ℝ)^r := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [scale,div_mul_eq_mul_div,signedPower_of_nonpos hr₀ (le_of_not_ge hx),signedPower,if_pos hy']
    rw [show 2*(y-x)^r/(2:ℝ)^r=2*((y-x)^r/(2:ℝ)^r) by ring]
    linarith only [convex]

private theorem power_bregman_of_le {p a b : ℝ} (hp : 2<p) (hab : a≤b) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*(b-a)^p≤|b|^p := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow (by linarith : p≠0)]
  let C := (2:ℝ)^(2-p)
  let F (t : ℝ) := |t|^p-|a|^p-p*signedPower (p-1) a*(t-a)-C*(t-a)^p
  have df (t : ℝ) : HasDerivAt F
      (p*signedPower (p-1) t-p*signedPower (p-1) a-C*(p*(t-a)^(p-1))) t := by
    have linear := (hasDerivAt_id t).sub_const a
    have constant := (abs_power_derivative t hp).sub_const (|a|^p)
    have power := (Real.hasDerivAt_rpow_const (x := t-a) (p := p) (Or.inr (by linarith))).comp t linear
    convert (constant.sub (linear.const_mul (p*signedPower (p-1) a))).sub (power.const_mul C) using 1 <;>
      first | rfl | ring
  have mono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (df t).hasDerivWithinAt)
    intro t ht
    have hat : a≤t := (interior_subset ht).1
    have bound := signedPower_strong_monotone (r := p-1) (by linarith) hat
    rw [show 1-(p-1)=2-p by ring] at bound
    change C*(t-a)^(p-1)≤_ at bound
    have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0≤p)
    nlinarith only [scaled]
  have hF : F a≤F b := mono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  dsimp only [F,C] at hF
  simp only [sub_self,mul_zero,Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

/-- A uniform lower bound for the power divergence, valid across zero. -/
theorem power_bregman {p a b : ℝ} (hp : 2<p) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*|b-a|^p≤|b|^p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_bregman_of_le hp h
  · have hNeg := power_bregman_of_le hp (neg_le_neg h)
    rw [abs_neg,abs_neg,show -b-(-a)=a-b by ring] at hNeg
    rw [abs_of_nonpos (sub_nonpos.mpr h),show -(b-a)=a-b by ring]
    simp only [signedPower_factor (show 1<p-1 by linarith),abs_neg] at hNeg ⊢
    nlinarith only [hNeg]


theorem zero_strip_variation_margin {p y y₀ S B : ℝ} (hp : 2<p)
    (hS : signedPower (p-1) y₀=S) :
    (p-1)*(B-|y₀|^p)+(2:ℝ)^(2-p)*|y-y₀|^p ≤ |y|^p-p*S*y+(p-1)*B := by
  have gap := power_bregman (a := y₀) (b := y) hp
  have prod := signedPower_mul_self (x := y₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring,hS] at prod
  rw [hS] at gap
  nlinarith only [gap,congrArg (fun x : ℝ ↦ p*x) prod]


end HlawkaTwoPlusTwo
end

section
open Set
open scoped BigOperators

namespace HlawkaDualInterpolation

theorem convex_negative_power {r : ℝ} (hr : r≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ ↦ x^r) := by
  have slope (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ ↦ x^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have differentiable : DifferentiableOn ℝ (fun x : ℝ ↦ x^r) (Ioi 0) :=
    fun x hx ↦ (slope x hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ)) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(slope x hx).deriv,(slope y hy).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hr

theorem negative_power_tangent {r x c : ℝ} (hr : r≤0) (hx : 0<x) (hc : 0<c) :
    c^r+(r*c^(r-1))*(x-c)≤x^r := by
  have convex := convex_negative_power hr
  have derivative : HasDerivAt (fun t : ℝ ↦ t^r) (r*c^(r-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  rcases lt_trichotomy c x with h | h | h
  · have secant := convex.le_slope_of_hasDerivAt (by exact hc) (by exact hx) h derivative
    rw [slope_def_field] at secant
    have inequality := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]
  · subst x
    simp
  · have secant := convex.slope_le_of_hasDerivAt (by exact hx) (by exact hc) h derivative
    rw [slope_def_field] at secant
    have inequality := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]

/-- The numerator at the interpolated exponent is bounded by its endpoint chord. -/
theorem log_affine_moment_chord {p₀ p₁ t b₀ b₁ x : ℝ}
    (hp₀ : 0<p₀) (hp₁ : 0<p₁) (ht : 0≤t) (ht₁ : t≤1) (hb₀ : 0<b₀) (hb₁ : 0<b₁) :
    (b₀^(1-t)*b₁^t)*|x|^((1-t)*p₀+t*p₁) ≤ (1-t)*(b₀*|x|^p₀)+t*(b₁*|x|^p₁) := by
  by_cases hx : x=0
  · have exponent : 0<(1-t)*p₀+t*p₁ := by
      rcases ht.eq_or_lt with h | h
      · simp [← h,hp₀]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hp₀.le) (mul_pos h hp₁)
    simp [hx,Real.zero_rpow hp₀.ne',Real.zero_rpow hp₁.ne',Real.zero_rpow exponent.ne']
  have base : 0 < |x| := abs_pos.mpr hx
  calc
    _ = (b₀*|x|^p₀)^(1-t)*(b₁*|x|^p₁)^t := by
      rw [Real.mul_rpow hb₀.le (Real.rpow_nonneg base.le _),
        Real.mul_rpow hb₁.le (Real.rpow_nonneg base.le _),
        ← Real.rpow_mul base.le,← Real.rpow_mul base.le,Real.rpow_add base]
      ring_nf
    _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht₁) ht
      (mul_nonneg hb₀.le (Real.rpow_nonneg base.le _)) (mul_nonneg hb₁.le (Real.rpow_nonneg base.le _)) (by ring)

/-- Geometric interpolation of the dual coefficients gives an arithmetic
bound on the primal budget, with reciprocal-exponent interpolation weights. -/
theorem budget_log_affine_chord {r₀ r₁ t a₀ a₁ : ℝ}
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ht : 0≤t) (ht₁ : t≤1) (ha₀ : 0<a₀) (ha₁ : 0<a₁) :
    let r := (1-t)*r₀+t*r₁
    ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)
      ≤ ((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁ := by
  dsimp only
  let r := (1-t)*r₀+t*r₁
  change ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)≤((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁
  have hr : 0<r := by
    rcases ht.eq_or_lt with h | h
    · simp [r,← h,hr₀]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) (mul_pos h hr₁)
  have lam₀ : 0≤(1-t)*r₀/r := div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) hr.le
  have lam₁ : 0≤t*r₁/r := div_nonneg (mul_nonneg ht hr₁.le) hr.le
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg ha₀.le _) _)
    (Real.rpow_nonneg (Real.rpow_nonneg ha₁.le _) _),← Real.rpow_mul,← Real.rpow_mul,
    ← Real.rpow_mul,← Real.rpow_mul]
  · rw [show (-r₀)*((1-t)*(-1/r))=(1-t)*r₀/r by ring,
      show (-r₁)*(t*(-1/r))=t*r₁/r by ring]
    exact Real.geom_mean_le_arith_mean2_weighted lam₀ lam₁ ha₀.le ha₁.le (by rw [← add_div]; exact div_self hr.ne')
  all_goals positivity


/-- An affine lower comparison checked at weight vertices is valid at every
convex combination of those vertices. -/
theorem affine_domination_of_vertices {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (c : ι → ℝ) (hc : ∀ i, 0<c i) (w : ν → ι → ℝ) (hPositive : ∀ i, 0<∑ v,mix v*w v i)
    (β : ν → κ → ℝ) (A : κ → ℝ) (B : ι → ℝ) (hB : ∀ i, 0≤B i)
    (hVertices : ∀ v, (∑ j,β v j*A j) ≤
        ∑ i,((c i)^r+(r*(c i)^(r-1))*(w v i-c i))*B i) :
    (∑ j,(∑ v,mix v*β v j)*A j) ≤ ∑ i,(∑ v,mix v*w v i)^r*B i := by
  let L (i : ι) (x : ℝ) := (r*(c i)^(r-1))*x+((c i)^r-(r*(c i)^(r-1))*c i)
  have affine (i : ι) (x : ℝ) : L i x=(c i)^r+(r*(c i)^(r-1))*(x-c i) := by dsimp [L]; ring
  have weights (i : ι) : (∑ v,mix v*L i (w v i))=L i (∑ v,mix v*w v i) := by
    dsimp [L]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum,hmass,one_mul]
    apply congrArg₂ (·+·) _ rfl
    apply Finset.sum_congr rfl
    intro v _
    ring
  calc
    _ = ∑ v,mix v*(∑ j,β v j*A j) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ v,mix v*(∑ i,L i (w v i)*B i) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hw v)
      simpa only [affine] using hVertices v
    _ = ∑ i,L i (∑ v,mix v*w v i)*B i := by
      simp only [Finset.mul_sum,← mul_assoc,← weights,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by rw [affine]; exact negative_power_tangent hr (hPositive i) (hc i)) (hB i)

theorem budget_of_vertex_coefficients {ι ν : Type*} [Fintype ι] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (β : ν → ι → ℝ) (hβ : ∀ v i, 0<β v i) (C : ν → ℝ)
    (hC : ∀ v, (∑ i,(β v i)^r)≤C v) :
    (∑ i,(∑ v,mix v*β v i)^r)≤∑ v,mix v*C v := by
  calc
    _ ≤ ∑ i,∑ v,mix v*(β v i)^r := by
      apply Finset.sum_le_sum
      intro i _
      exact (convex_negative_power hr).map_sum_le (fun v _ ↦ hw v) hmass (fun v _ ↦ hβ v i)
    _ = ∑ v,mix v*(∑ i,(β v i)^r) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hC v) (hw v)

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (M/2)*y^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

private theorem concave_sub_quadratic {lo hi M : ℝ} {F D DD : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    ConcaveOn ℝ (Icc lo hi) (fun x : ℝ ↦ F x-(M/2)*x^2) := by
  have linear (x : ℝ) : HasDerivAt (fun y : ℝ ↦ M*y) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  exact
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ D x-M*x) (f'' := fun x ↦ DD x-M)
      (convex_Icc lo hi) (hF.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
      (fun x hx ↦ (hD x hx).sub (quadratic_derivative M x).hasDerivWithinAt)
      (fun x hx ↦ (hDD x hx).sub (linear x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonpos.mpr (hBound x hx))

/-- An upper bound on the second derivative controls the loss from using
endpoint lower bounds. -/
theorem lower_chord_of_second_derivative {lo hi M t : ℝ} {F D DD : ℝ → ℝ}
    (hInt : lo≤hi) (ht : 0≤t) (ht₁ : t≤1) (hM : 0≤M) (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    (1-t)*F lo+t*F hi-M*(hi-lo)^2/8 ≤ F ((1-t)*lo+t*hi) := by
  have concave := concave_sub_quadratic hF hD hDD hBound
  have h := concave.2 (show lo ∈ Icc lo hi from ⟨le_rfl,hInt⟩) (show hi ∈ Icc lo hi from ⟨hInt,le_rfl⟩)
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  have hVariance : (1-t)*lo^2+t*hi^2-((1-t)*lo+t*hi)^2=t*(1-t)*(hi-lo)^2 := by ring
  have hMax : t*(1-t)≤1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg (by positivity : 0≤M/2) (sq_nonneg (hi-lo)))
  nlinarith only [h,hScale,congrArg (fun x : ℝ ↦ M/2*x) hVariance]

theorem upper_taylor_of_second_derivative {s M : ℝ} {F D DD : ℝ → ℝ}
    (hs : 0≤s) (hF : ContinuousOn F (Icc 0 s)) (hD₀ : HasDerivAt F (D 0) 0)
    (hD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt F (D x) (interior (Icc 0 s)) x)
    (hDD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt D (DD x) (interior (Icc 0 s)) x)
    (hBound : ∀ x ∈ interior (Icc 0 s), DD x≤M) :
    F s≤F 0+s*D 0+(M/2)*s^2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have concave := concave_sub_quadratic hF hD hDD hBound
  have secant := concave.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h
    (hD₀.sub (quadratic_derivative M 0))
  rw [slope_def_field,sub_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,mul_zero,sub_zero] at secant
  have scaled := (div_le_iff₀ h).mp secant
  linarith only [scaled]


/-- A lower bound on the scalar cap from the light weight and a cyclic trial. -/
theorem light_cap_lower {q K w : ℝ} (hq : 1≤q) (hK : 1≤K) (hw : 0≤w) (hw₂ : w≤1/2) :
    1+q*((1-2*w)*(1-1/K))≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have inv_nonneg : 0≤1/K := div_nonneg zero_le_one Kpos.le
  have inv_le : 1/K≤1 := (div_le_iff₀ Kpos).2 (by simpa using hK)
  have bi := (convexOn_rpow hq).2 (show (1/K)∈Ici 0 from inv_nonneg)
    (show (2-1/K)∈Ici 0 by exact sub_nonneg.mpr (inv_le.trans (by norm_num)))
    hw (by linarith : 0≤1-w) (by ring : w+(1-w)=1)
  simp only [smul_eq_mul] at bi
  have change_mean : w*(1/K)+(1-w)*(2-1/K)=1+(1-2*w)*(1-1/K) := by ring
  rw [change_mean] at bi
  have mean_change : 0≤(1-2*w)*(1-1/K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr inv_le)
  exact (one_add_mul_self_le_rpow_one_add (by linarith only [mean_change]) hq).trans bi


theorem cyclic_trial_one_lower {p : ℝ} (hp : (11/4:ℝ)≤p) :
    (253/250:ℝ)≤(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hp₀ : 0<p := by linarith
  have hroot₁ : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp₀)
    simpa only [Real.one_rpow] using h
  have hroot_upper : (3:ℝ)^(1/p)≤759/509 := by
    have hlo : (1/p:ℝ)≤4/11 := (div_le_iff₀ hp₀).2 (by linarith)
    calc
      _ ≤ (3:ℝ)^(4/11:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      _ ≤ 759/509 := by
        apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0:ℝ)<11)).1
        rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),show (4/11:ℝ)*11=4 by norm_num,
          ← Nat.cast_ofNat (R := ℝ) (n := 4),Real.rpow_natCast,
          ← Nat.cast_ofNat (R := ℝ) (n := 11),Real.rpow_natCast]
        norm_num
  apply (le_div_iff₀ (by linarith only [hroot₁] : 0<3*((3:ℝ)^(1/p)-1))).2
  linarith only [hroot_upper]


theorem small_weight_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K)
    (hw : 0≤w) (hwU : w≤(47/100:ℝ))
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (27/52900:ℝ)<δ := by
  have hq : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hMoment := light_cap_lower (q := p/(p-1)) (by linarith only [hq])
    (by linarith only [hK]) hw (by linarith only [hwU])
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have h1 : (3/50:ℝ)≤1-2*w := by linarith only [hwU]
  have h2 : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have prod := mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤3/253) (by linarith only [h1])
  have prodq := mul_le_mul hq prod (by positivity : 0≤(3/50:ℝ)*(3/253)) (by linarith only [hq])
  linarith only [prodq,hMoment,hcap]


theorem light_cap_quadratic {q K w : ℝ} (hqL : (33/23:ℝ)≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(3/20)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have h_inv : 0<1/K := one_div_pos.mpr Kpos
  have hd₀ : 0≤d := sub_nonneg.mpr ((div_le_iff₀ Kpos).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp [d]; linarith
  let G (x : ℝ) := x^q-(3/20)*(x-1)^2
  let D (x : ℝ) := q*x^(q-1)-(3/10)*(x-1)
  let DD (x : ℝ) := q*(q-1)*x^(q-2)-3/10
  have d₁ (x : ℝ) (hx : 0<x) : HasDerivAt G (D x) x := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := q) (Or.inl hx.ne')).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3/20))
    convert h using 1 <;> first | rfl | (dsimp [D]; simp; ring)
  have d₂ (x : ℝ) (hx : 0<x) : HasDerivAt D (DD x) x := by
    have h := ((Real.hasDerivAt_rpow_const (x := x) (p := q-1) (Or.inl hx.ne')).const_mul q).sub
      (((hasDerivAt_id x).sub_const 1).const_mul (3/10))
    convert h using 1 <;> first | rfl | (dsimp [DD]; simp; ring)
  have positive (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0<x := by linarith only [hx.1,hd₁]
  have lower (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0≤DD x := by
    have powLower : (1/2:ℝ)≤x^(q-2) := by
      have bound := Real.rpow_le_rpow_of_nonpos (positive x hx) (by linarith only [hx.2,hd₁] : x≤2)
        (sub_nonpos.mpr hqU)
      have tiny := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by linarith only [hqL] : (-1:ℝ)≤q-2)
      rw [Real.rpow_neg_one] at tiny
      norm_num at tiny
      exact tiny.trans bound
    have product := mul_le_mul (show (33/23:ℝ)≤q from hqL) (show (10/23:ℝ)≤q-1 by linarith)
      (by norm_num : (0:ℝ)≤10/23) (by linarith)
    have combined := mul_le_mul product powLower (by norm_num : (0:ℝ)≤1/2) (by linarith only [product])
    dsimp [DD]
    linarith only [combined]
  have cv : ConvexOn ℝ (Icc (1-d) (1+d)) G := convexOn_of_hasDerivWithinAt2_nonneg
    (convex_Icc _ _) (fun x hx ↦ (d₁ x (positive x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (d₁ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ (d₂ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ lower x (interior_subset hx))
  have jensen := cv.2 (show 1-d∈Icc (1-d) (1+d) from ⟨le_rfl,by linarith⟩)
    (show 1+d∈Icc (1-d) (1+d) from ⟨by linarith,le_rfl⟩)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at jensen
  rw [show (1/2:ℝ)*(1-d)+1/2*(1+d)=1 by ring] at jensen
  dsimp only [G] at jensen
  simp only [Real.one_rpow] at jensen
  have average : 1+(3/20)*d^2≤(1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q := by nlinarith only [jensen]
  have ordered := Real.rpow_le_rpow (by linarith : 0≤1-d) (by linarith : 1-d≤1+d)
    (by linarith only [hqL] : 0≤q)
  have shifted := mul_le_mul_of_nonneg_left ordered (by linarith only [hw] : 0≤1/2-w)
  have rise : (1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q≤w*(1-d)^q+(1-w)*(1+d)^q := by nlinarith only [shifted]
  have lowerEnd : 1-d=1/K := by dsimp [d]; ring
  have upperEnd : 1+d=2-1/K := by dsimp [d]; ring
  have h := average.trans rise
  rw [lowerEnd,upperEnd] at h
  exact h


/-- Averaging the two symmetric second derivatives gives the quadratic coefficient
at the center throughout the full interval. -/
theorem light_cap_centered_quadratic {q K w : ℝ} (hqL : 1≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(q*(q-1)/2)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hd : 0≤d := sub_nonneg.mpr ((div_le_iff₀ hK₀).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp only [d]; linarith only [one_div_pos.mpr hK₀]
  let F (t : ℝ) := ((1-t)^q+(1+t)^q)/2
  let D (t : ℝ) := (-q*(1-t)^(q-1)+q*(1+t)^(q-1))/2
  let DD (t : ℝ) := q*(q-1)*((1-t)^(q-2)+(1+t)^(q-2))/2
  have positive {t : ℝ} (ht : t∈Icc 0 d) : 0<1-t ∧ 0<1+t :=
    ⟨sub_pos.mpr (ht.2.trans_lt hd₁),by linarith only [ht.1]⟩
  have leftSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1-z)^r) (-r*(1-t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl (positive ht).1.ne'))
  have rightSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1+z)^r) (r*(1+t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl (positive ht).2.ne'))
  have first (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt F (D t) t :=
    ((leftSide t ht q).add (rightSide t ht q)).div_const 2
  have second (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt D (DD t) t := by
    have h := (((leftSide t ht (q-1)).const_mul (-q)).add
      ((rightSide t ht (q-1)).const_mul q)).div_const 2
    have identity : DD t=((-q)*(-(q-1)*(1-t)^(q-1-1))+q*((q-1)*(1+t)^(q-1-1)))/2 := by
      dsimp only [DD]
      rw [show q-1-1=q-2 by ring]
      ring
    rw [identity]
    exact h
  have bound (t : ℝ) (ht : t∈Icc 0 d) : q*(q-1)≤DD t := by
    have nq : q-2≤0 := sub_nonpos.mpr hqU
    have a := negative_power_tangent nq (positive ht).1 (zero_lt_one : (0:ℝ)<1)
    have b := negative_power_tangent nq (positive ht).2 (zero_lt_one : (0:ℝ)<1)
    simp only [Real.one_rpow, mul_one] at a b
    have average : 1≤((1-t)^(q-2)+(1+t)^(q-2))/2 := by linarith only [a,b]
    have h := mul_le_mul_of_nonneg_left average (by positivity : 0≤q*(q-1))
    dsimp only [DD]
    linarith only [h]
  have taylor := upper_taylor_of_second_derivative (M := -(q*(q-1))) hd
    (fun t ht ↦ (first t ht).neg.continuousAt.continuousWithinAt)
    (first 0 ⟨le_rfl,hd⟩).neg
    (fun t ht ↦ (first t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (second t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ neg_le_neg (bound t (interior_subset ht)))
  simp only [Pi.neg_apply,show F 0=1 by simp [F], show D 0=0 by simp [D],neg_zero,mul_zero,add_zero] at taylor
  have centered : 1+q*(q-1)/2*d^2≤F d := by linarith only [taylor]
  have rise := Real.rpow_le_rpow (positive (t := d) ⟨hd,le_rfl⟩).1.le
    (by linarith only [hd] : 1-d≤1+d) (zero_le_one.trans hqL)
  have weighted := mul_le_mul_of_nonneg_left rise (show 0≤1/2-w by linarith only [hw])
  have shifted : F d≤w*(1-d)^q+(1-w)*(1+d)^q := by
    dsimp only [F]
    linarith only [weighted]
  rw [show 1-d=1/K by dsimp only [d]; ring,show 1+d=2-1/K by dsimp only [d]; ring] at shifted
  exact centered.trans shifted


theorem half_contact_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K) (hw : w≤1/2)
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (1/100000:ℝ)<δ := by
  have hp₀ : 0<p-1 := by linarith
  have hqL : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ hp₀).2 (by linarith)
  have hqU : p/(p-1)≤2 := (div_le_iff₀ hp₀).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have hStep : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have hSquare := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/253) hStep 2
  have hQuadratic := light_cap_quadratic hqL hqU (by linarith only [hK]) hw
  linarith only [hSquare,hQuadratic,hcap]


/-- A Hessian lower bound pays for the displacement of a sampled center
from a true stationary point. The path is parameterized on the unit interval. -/
theorem lower_of_two_direction_curvature {m gx gy dx dy : ℝ} {F D DD : ℝ → ℝ}
    (hm : 0<m) (hF : ContinuousOn F (Icc 0 1))
    (hD₀ : HasDerivAt F (gx*dx+gy*dy) 0) (hOrigin : D 0=gx*dx+gy*dy)
    (hD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt F (D x) (interior (Icc 0 1)) x)
    (hDD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt D (DD x) (interior (Icc 0 1)) x)
    (hBound : ∀ x ∈ interior (Icc 0 1), m*(dx^2+dy^2)≤DD x) :
    F 0-(gx^2+gy^2)/(2*m)≤F 1 := by
  have start : HasDerivAt F (D 0) 0 := hOrigin.symm ▸ hD₀
  have taylor := upper_taylor_of_second_derivative (s := (1:ℝ))
    (M := -m*(dx^2+dy^2)) zero_le_one hF.neg start.neg
    (fun x hx ↦ (hD x hx).neg) (fun x hx ↦ (hDD x hx).neg)
    (fun x hx ↦ by rw [neg_mul]; exact neg_le_neg (hBound x hx))
  simp only [Pi.neg_apply,one_mul,one_pow,mul_one,hOrigin] at taylor
  have center : -(gx^2+gy^2)/(2*m)≤gx*dx+gy*dy+(m/2)*(dx^2+dy^2) := by
    apply (div_le_iff₀ (by positivity : 0<2*m)).2
    nlinarith only [sq_nonneg (m*dx+gx),sq_nonneg (m*dy+gy)]
  rw [neg_div] at center
  nlinarith only [taylor,center]


end HlawkaDualInterpolation
end

section
open Set Real
open scoped BigOperators

namespace HlawkaDualHalfFar

private noncomputable def exponentPower (x p : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (Real.log x * p)

private theorem exponentPower_eq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    exponentPower x p = x ^ p := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [exponentPower, Real.zero_rpow hp.ne']
  · simp [exponentPower, h.ne', Real.rpow_def_of_pos h]

private theorem exponentPower_derivative (x p : ℝ) :
    HasDerivAt (exponentPower x) (Real.log x * exponentPower x p) p := by
  by_cases hx : x = 0
  · subst x
    rw [show exponentPower 0 = fun _ ↦ 0 by funext q; simp [exponentPower]]
    simpa using hasDerivAt_const p (0 : ℝ)
  · rw [show exponentPower x = fun t ↦ Real.exp (Real.log x * t) by
      funext q; simp [exponentPower, hx]]
    convert (((hasDerivAt_id' p).const_mul (Real.log x)).exp) using 1
    ring

private theorem exponentPower_curvature {x p : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hp : (27/10 : ℝ) ≤ p) :
    0 ≤ Real.log x ^ 2 * exponentPower x p ∧
    Real.log x ^ 2 * exponentPower x p ≤ (2/25 : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [exponentPower]
  have hp₀ : 0 < p := by linarith
  rw [exponentPower_eq h.le hp₀, Real.rpow_def_of_pos h]
  refine ⟨by positivity, ?_⟩
  let y := -Real.log x * p / 2
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h.le hx₁)) hp₀.le) (by norm_num)
  have scaled : (y * Real.exp (-y)) ^ 2 ≤ Real.exp (-1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_exp_neg_le_exp_neg_one y) 2
  have hsv : Real.exp (2 : ℝ) ≥ 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at hsum ⊢
    exact hsum
  have hexp : Real.exp (-1 : ℝ) ^ 2 ≤ 1 / 7 := by
    rw [pow_two, ← Real.exp_add, show (-1:ℝ)+(-1) = -(2:ℝ) by norm_num, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) hsv
  have hform : (y * Real.exp (-y)) ^ 2 =
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    rw [mul_pow, pow_two (Real.exp (-y)), ← Real.exp_add,
      show -y + -y = Real.log x * p by dsimp [y]; ring]
    dsimp [y]
    ring
  rw [hform] at scaled
  have hsmall : ((27/20 : ℝ)^2) * (Real.log x ^ 2 * Real.exp (Real.log x * p)) ≤
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [hsmall.trans (scaled.trans hexp)]

/-- An exponent interval costs at most its squared width divided by fifty.
The positive perspectives have total coefficient two, and the negative
perspectives only decrease the second derivative. -/
theorem exponent_lower_chord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {z : κ → ℝ} {lo hi t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
    (hm : ∑ i, a i ≤ 2) (hlo : (27/10:ℝ) ≤ lo) (hInt : lo ≤ hi)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t)*(∑ i, a i*(x i)^lo - ∑ i, b i*(z i)^lo) +
      t*(∑ i, a i*(x i)^hi - ∑ i, b i*(z i)^hi) - (hi-lo)^2/50 ≤
        (∑ i, a i*(x i)^((1-t)*lo+t*hi) - ∑ i, b i*(z i)^((1-t)*lo+t*hi)) := by
  let F p := ∑ i, a i*exponentPower (x i) p - ∑ i, b i*exponentPower (z i) p
  let D p := ∑ i, (a i * Real.log (x i))*exponentPower (x i) p -
    ∑ i, (b i * Real.log (z i))*exponentPower (z i) p
  let DD p := ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) -
    ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p)
  have d p : HasDerivAt F (D p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i))
    simpa only [F, D, mul_assoc] using left.fun_sub right
  have dd p : HasDerivAt D (DD p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i * Real.log (x i)))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i * Real.log (z i)))
    simpa only [D, DD, pow_two, mul_assoc] using left.fun_sub right
  have bound p (hp : p ∈ interior (Icc lo hi)) : DD p ≤ 4/25 := by
    have hp₀ := hlo.trans (interior_subset hp).1
    have hL : ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) ≤ ∑ i, a i*(2/25:ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (exponentPower_curvature (hx i).1 (hx i).2 hp₀).2 (ha i)
    have hR : 0 ≤ ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (exponentPower_curvature (hz i).1 (hz i).2 hp₀).1
    rw [← Finset.sum_mul] at hL
    dsimp only [DD]
    linarith only [hL, hR, hm]
  have chord := HlawkaDualInterpolation.lower_chord_of_second_derivative
    hInt ht ht₁ (by norm_num : (0:ℝ)≤4/25) (fun p _ ↦ (d p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (d p).hasDerivWithinAt) (fun p _ ↦ (dd p).hasDerivWithinAt) bound
  have change p (hp : 0 < p) : F p = ∑ i, a i*(x i)^p - ∑ i, b i*(z i)^p := by
    simp only [F]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) (exponentPower_eq (hx i).1 hp)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) (exponentPower_eq (hz i).1 hp)
  have hmean : lo ≤ (1-t)*lo+t*hi := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hInt)]
  rw [change lo (by linarith), change hi (by linarith), change _ (by linarith)] at chord
  nlinarith only [chord]


open HlawkaTwoPlusTwo

noncomputable def perspective (p m f : ℝ) : ℝ := m*|f/m|^p

theorem perspective_tangent {p m₀ f₀ m f : ℝ} (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) :
    ((1-p)*|f₀/m₀|^p)*m+(p*signedPower (p-1) (f₀/m₀))*f ≤ perspective p m f := by
  have hline (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < m₀ + (m-m₀)*t := by
    have h := mul_nonneg ht.1 hm.le
    rcases ht.2.eq_or_lt with h₁ | h₁
    · rw [h₁]; linarith
    · nlinarith only [mul_pos (sub_pos.mpr h₁) hm₀, h]
  have line := powPerspective_tangent (a := m₀) (b := m-m₀) (x := f₀) (v := f-f₀)
    hp (zero_le_one : (0:ℝ)≤1) hline
  have moment := signedPower_mul_self (x := f₀/m₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  simp only [powPerspective, powPerspectiveDeriv, mul_zero, add_zero, one_mul, mul_one,
    add_sub_cancel, perspective] at line ⊢
  convert line using 1
  rw [← moment]
  field_simp [hm₀.ne']
  ring

private theorem convex_abs_power {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun f : ℝ ↦ |f|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hTriangle : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply (Real.rpow_le_rpow (abs_nonneg _) hTriangle (zero_le_one.trans hp)).trans
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem perspective_jensen {ι : Type*} [Fintype ι] {p M : ℝ} {l m f : ι → ℝ}
    (hp : 1 ≤ p) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 < m i)
    (hM : 0 < M) (hMass : M = ∑ i, l i*m i) :
    perspective p M (∑ i, l i*f i) ≤ ∑ i, l i*perspective p (m i) (f i) := by
  let u i := l i*m i/M
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg (hl i) (hm i).le) hM.le
  have hu₁ : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, ← hMass, div_self hM.ne']
  have eq_mean : (∑ i, u i*(f i/m i)) = (∑ i, l i*f i)/M := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [(hm i).ne', hM.ne']
  have j := (convex_abs_power hp).map_sum_le (t := Finset.univ) (w := u) (p := fun i ↦ f i/m i)
    (fun i _ ↦ hu i) hu₁ (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, eq_mean] at j
  have b := mul_le_mul_of_nonneg_left j hM.le
  unfold perspective
  rw [Finset.mul_sum] at b
  have same : ∑ i, M*(u i*|f i/m i|^p) = ∑ i, l i*(m i*|f i/m i|^p) := by
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [hM.ne']
  rwa [same] at b


/-- Integer powers certify both directions of each rational endpoint enclosure. -/
theorem power_enclosure {x lower upper : ℝ} {n d : ℕ}
    (hx : 0 ≤ x) (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hd : 0 < d)
    (hL : lower^d ≤ x^n) (hU : x^n ≤ upper^d) :
    lower ≤ x^((n:ℝ)/d) ∧ x^((n:ℝ)/d) ≤ upper := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have exponent : ((n:ℝ)/d)*(d:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hd'.ne'
  have value : (x^((n:ℝ)/d))^(d:ℝ)=x^n := by
    rw [← Real.rpow_mul hx, exponent, Real.rpow_natCast]
  have nonnegative := Real.rpow_nonneg hx ((n:ℝ)/d)
  refine ⟨(Real.rpow_le_rpow_iff hl nonnegative hd').1 ?_,
    (Real.rpow_le_rpow_iff nonnegative hu hd').1 ?_⟩
  · rwa [value, Real.rpow_natCast]
  · rwa [value, Real.rpow_natCast]


private theorem weighted_sum_swap {β T : Type*} [Fintype β] [Fintype T]
    (l : β → ℝ) (u : β → T → ℝ) :
    ∑ k, l k*(∑ i, u k i) = ∑ i, ∑ k, l k*u k i := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A common tangent and convexity transfer a verified corner bound to a mixture. -/
theorem perspective_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hp : 1 ≤ p) (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ j, 0 < n j) (hN : ∀ k j, 0 < N k j)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn' : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (corners : ∀ k, gap ≤ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let avg (u : β → ℝ) := ∑ k, l k*u k
  have avg_sub (u v : β → ℝ) : avg (fun k ↦ u k-v k) = avg u-avg v := by
    simp only [avg, mul_sub, Finset.sum_sub_distrib]
  have hA i : avg (fun k ↦ c i*(a i*M k i+b i*F k i)) = c i*(a i*m i+b i*f i) := by
    rw [hm i, hf i]
    simp only [avg, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : perspective p (n j) (g j) ≤ avg (fun k ↦ perspective p (N k j) (G k j)) := by
    rw [hg j]
    exact perspective_jensen hp hl (fun k ↦ hN k j) (hn j) (hn' j)
  calc
    gap = avg (fun _ ↦ gap) := by simp [avg, ← Finset.sum_mul, hl₁]
    _ ≤ avg (fun k ↦ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) := by
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = ∑ i, c i*(a i*m i+b i*f i) - ∑ j, avg (fun k ↦ perspective p (N k j) (G k j)) := by
      rw [avg_sub]
      congr 1
      · exact (weighted_sum_swap l (fun k i ↦ c i*(a i*M k i+b i*F k i))).trans
          (Finset.sum_congr rfl (fun i _ ↦ hA i))
      · exact weighted_sum_swap l (fun k j ↦ perspective p (N k j) (G k j))
    _ ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
      exact sub_le_sub (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
        (Finset.sum_le_sum fun j _ ↦ hB j)


theorem perspective_gap_of_exponents {I J : Type*} [Fintype I] [Fintype J]
    {lo hi p : ℝ} {c m f : I → ℝ} {n g : J → ℝ}
    (hlo : (27/10:ℝ) ≤ lo) (hInt : lo < hi) (hp : p ∈ Icc lo hi)
    (hcm : ∀ i, 0 ≤ c i*m i) (hn : ∀ j, 0 ≤ n j)
    (hf : ∀ i, |f i/m i| ≤ 1) (hg : ∀ j, |g j/n j| ≤ 1) (hMass : ∑ i, c i*m i ≤ 2)
    (hL : (hi-lo)^2/50 ≤ ∑ i, c i*perspective lo (m i) (f i) - ∑ j, perspective lo (n j) (g j))
    (hU : (hi-lo)^2/50 ≤ ∑ i, c i*perspective hi (m i) (f i) - ∑ j, perspective hi (n j) (g j)) :
    0 ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let t := (p-lo)/(hi-lo)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hInt.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hInt)).2 (by linarith [hp.2])
  have hMix : (1-t)*lo+t*hi=p := by
    dsimp only [t]
    field_simp [ne_of_gt (sub_pos.mpr hInt)]
    ring
  have bound := exponent_lower_chord hcm hn (fun i ↦ ⟨abs_nonneg _,hf i⟩) (fun j ↦ ⟨abs_nonneg _,hg j⟩)
    hMass hlo hInt.le ht ht₁
  rw [hMix] at bound
  simp only [perspective] at hL hU ⊢
  simp only [mul_assoc] at bound
  have left := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁)
  have right := mul_le_mul_of_nonneg_left hU ht
  nlinarith only [bound, left, right]


theorem perspective_linear_lower {p m₀ f₀ m f a b e : ℝ}
    (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) (hf : |f| ≤ m)
    (hA : a+e ≤ (1-p)*|f₀/m₀|^p) (hB : |b-p*signedPower (p-1) (f₀/m₀)| ≤ e) :
    a*m+b*f ≤ perspective p m f := by
  have he : 0 ≤ e := (abs_nonneg _).trans hB
  have move : (b-p*signedPower (p-1) (f₀/m₀))*f≤e*m := by
    calc
      _ ≤ |(b-p*signedPower (p-1) (f₀/m₀))*f| := le_abs_self _
      _ = |b-p*signedPower (p-1) (f₀/m₀)| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul hB hf (abs_nonneg _) he
  refine le_trans ?_ (perspective_tangent (f₀ := f₀) hp hm₀ hm)
  nlinarith only [move, mul_le_mul_of_nonneg_right hA hm.le]

theorem perspective_linear_upper {p m f lo hi a b : ℝ}
    (hp : 1 ≤ p) (hm : 0 < m) (hlo : lo ≤ f/m) (hhi : f/m ≤ hi)
    (hL : |lo|^p ≤ a+b*lo) (hU : |hi|^p ≤ a+b*hi) :
    perspective p m f ≤ a*m+b*f := by
  have limit : |f/m|^p ≤ a+b*(f/m) := by
    rcases (hlo.trans hhi).eq_or_lt with h | h
    · have hf : lo=f/m := hlo.antisymm (h ▸ hhi)
      rwa [← hf]
    let t := (f/m-lo)/(hi-lo)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h.le)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (by linarith)
    have total : (1-t)*lo+t*hi=f/m := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h), hm.ne']
      ring
    have chord := (convex_abs_power hp).2 (mem_univ lo) (mem_univ hi)
      (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul, total] at chord
    nlinarith only [chord, congrArg (fun u ↦ b*u) total, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hU ht]
  have scaled := mul_le_mul_of_nonneg_left limit hm.le
  have normal : m*(a+b*(f/m))=a*m+b*f := by
    field_simp [hm.ne']
  rw [normal] at scaled
  exact scaled


abbrev Corner := Fin 2 × Fin 2 × Fin 2 × Fin 2

def cornerCoordinate {R : Type*} (lo hi : Fin 4 → R) (c : Corner) : Fin 4 → R :=
  ![if c.1=0 then lo 0 else hi 0, if c.2.1=0 then lo 1 else hi 1,
    if c.2.2.1=0 then lo 2 else hi 2, if c.2.2.2=0 then lo 3 else hi 3]

def mixedCoordinate {R : Type*} [Ring R] (lo hi t : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ (1-t i)*lo i+t i*hi i

noncomputable def cornerWeight (t : Fin 4 → ℝ) (c : Corner) : ℝ :=
  (if c.1=0 then 1-t 0 else t 0)*(if c.2.1=0 then 1-t 1 else t 1)*
    (if c.2.2.1=0 then 1-t 2 else t 2)*(if c.2.2.2=0 then 1-t 3 else t 3)

theorem cornerWeight_nonnegative {t : Fin 4 → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (c : Corner) :
    0 ≤ cornerWeight t c := by
  unfold cornerWeight
  repeat' apply mul_nonneg
  all_goals split <;> first | exact sub_nonneg.mpr (ht _).2 | exact (ht _).1

theorem cornerWeight_total (t : Fin 4 → ℝ) : ∑ c, cornerWeight t c = 1 := by
  simp [cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

def lightMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]

def ray {R : Type*} [Ring R] (u : Fin 4 → R) : Fin 3 → R := ![u 2, u 2+(1-u 2)*u 3, 1]

def lightValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) (i : Fin 3) : R :=
  lightMass e u i * ray u i

theorem lightMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightMass e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightMass e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightMass,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring

theorem lightValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightValue e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightValue e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightValue,lightMass,ray,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring


def positiveProfile {R : Type*} (m : Fin 3 → R) (mean : R) : Fin 4 → R :=
  ![m 0,m 1,m 2,mean]

def pairedProfile {R : Type*} [Add R] (m : Fin 3 → R) : Fin 3 → R :=
  ![m 0+m 1,m 0+m 2,m 1+m 2]

theorem positiveProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} {s : ℝ} {S : β → ℝ}
    (hm : ∀ i, m i=∑ k, l k*M k i) (hs : s=∑ k, l k*S k) (i : Fin 4) :
    positiveProfile m s i = ∑ k, l k*positiveProfile (M k) (S k) i := by
  fin_cases i <;> simp [positiveProfile,hm,hs]

theorem pairedProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} (hm : ∀ i, m i=∑ k, l k*M k i) (i : Fin 3) :
    pairedProfile m i = ∑ k, l k*pairedProfile (M k) i := by
  fin_cases i <;> simp [pairedProfile,hm,mul_add,Finset.sum_add_distrib]

private theorem linear_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f a b : ℝ}
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k) :
    ∑ k, l k*(a*M k+b*F k) = a*m+b*f := by
  rw [hm,hf]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem linear_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {d e n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (upper : ∀ j, perspective p (n j) (g j) ≤ d j*n j+e j*g j)
    (corners : ∀ k, gap ≤ (∑ i, c i*(a i*M k i+b i*F k i)) - (∑ j, (d j*N k j+e j*G k j))) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let A (k : β) (i : I) := c i*(a i*M k i+b i*F k i)
  let B (k : β) (j : J) := d j*N k j+e j*G k j
  have hA i : ∑ k, l k*A k i = c i*(a i*m i+b i*f i) := by
    simp only [A,← linear_average (hm i) (hf i),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : ∑ k, l k*B k j = d j*n j+e j*g j := linear_average (hn j) (hg j)
  calc
    gap = ∑ k, l k*gap := by simp [← Finset.sum_mul,hl₁]
    _ ≤ ∑ k, l k*((∑ i, A k i)-(∑ j, B k j)) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = (∑ i, c i*(a i*m i+b i*f i))-(∑ j, (d j*n j+e j*g j)) := by
      rw [show (∑ k, l k*((∑ i, A k i)-(∑ j, B k j))) =
        (∑ k, l k*(∑ i, A k i))-(∑ k, l k*(∑ j, B k j)) by
          simp only [mul_sub,Finset.sum_sub_distrib], weighted_sum_swap l A, weighted_sum_swap l B]
      simp only [hA,hB]
    _ ≤ _ := sub_le_sub
      (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
      (Finset.sum_le_sum fun j _ ↦ upper j)


theorem lightMass_total (e : ℝ) (u : Fin 4 → ℝ) : ∑ i, lightMass e u i=1 := by
  simp [lightMass,Fin.sum_univ_three]
  ring

def cubePositiveMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightMass e u) 1

def cubePositiveValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightValue e u) (∑ i, lightValue e u i)

def cubePairMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightMass e u)

def cubePairValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightValue e u)

def relativeCoeff {R : Type*} [Ring R] (c : R) : Fin 4 → R := ![1-c,1-c,1-c,1+c]

theorem cubePositiveMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveMass e (cornerCoordinate lo hi k) i := by
  exact positiveProfile_mix (lightMass_mix e lo hi t) (by simp [cornerWeight_total]) i

theorem cubePositiveValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveValue e (cornerCoordinate lo hi k) i := by
  apply positiveProfile_mix (lightValue_mix e lo hi t) _ i
  exact (Finset.sum_congr rfl (fun j _ ↦ lightValue_mix e lo hi t j)).trans
    (weighted_sum_swap (cornerWeight t) (fun k j ↦ lightValue e (cornerCoordinate lo hi k) j)).symm

theorem cubePairMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairMass e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightMass_mix e lo hi t) i

theorem cubePairValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairValue e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightValue_mix e lo hi t) i

private theorem average_ratio {β : Type*} [Fintype β] {l M F : β → ℝ} {m f lo hi : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ lo*M k≤F k ∧ F k≤hi*M k) :
    0 < m ∧ lo*m≤f ∧ f≤hi*m := by
  have some : ∃ k, 0 < l k := by
    by_contra h
    push Not at h
    have zero := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ (h k).antisymm (hl k))
    simp [hl₁] at zero
  obtain ⟨k,hk⟩ := some
  constructor
  · rw [hm]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hl i) (corners i).1.le)
      ⟨k,Finset.mem_univ _,mul_pos hk (corners k).1⟩
  rw [hm,hf]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corners i).2.1 (hl i)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (corners i).2.2 (hl i)

theorem relative_coeff_total (e c : ℝ) (u : Fin 4 → ℝ) :
    ∑ i, relativeCoeff c i*cubePositiveMass e u i=2 := by
  have mass := lightMass_total e u
  rw [Fin.sum_univ_three] at mass
  simp [relativeCoeff,cubePositiveMass,positiveProfile,Fin.sum_univ_four]
  nlinarith only [mass,congrArg (fun y ↦ c*y) mass]


def NormalizedCube (e : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  (∀ k i, 0 < cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i| ≤ cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0 < cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j| ≤ cubePairMass e (cornerCoordinate lo hi k) j)

private theorem normalized_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ |F k|≤M k) : 0 < m ∧ |f|≤m := by
  have h := average_ratio (lo := -1) (hi := 1) hl hl₁ hm hf fun k ↦ by
    simpa only [neg_one_mul,one_mul] using And.intro (corners k).1 (abs_le.mp (corners k).2)
  exact ⟨h.1,abs_le.mpr (by simpa only [neg_one_mul,one_mul] using h.2)⟩

private theorem normalized_cube_positive {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (i : Fin 4) :
    0 < cubePositiveMass e (mixedCoordinate lo hi t) i ∧
      |cubePositiveValue e (mixedCoordinate lo hi t) i| ≤ cubePositiveMass e (mixedCoordinate lo hi t) i :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePositiveMass_mix e lo hi t i) (cubePositiveValue_mix e lo hi t i) (fun k ↦ h.1 k i)

private theorem normalized_cube_pair {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (j : Fin 3) :
    0 < cubePairMass e (mixedCoordinate lo hi t) j ∧
      |cubePairValue e (mixedCoordinate lo hi t) j| ≤ cubePairMass e (mixedCoordinate lo hi t) j :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j) (fun k ↦ h.2 k j)

noncomputable def cubeGap (p e c : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i)) -
    ∑ j, perspective p (cubePairMass e u j) (cubePairValue e u j)

def cubeAnchor {R : Type*} [Field R] (e : R) (lo hi : Fin 4 → R) (i : Fin 4) : R :=
  cubePositiveValue e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i /
    cubePositiveMass e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i

structure EndpointSupport (e c p gap : ℝ) (lo hi : Fin 4 → ℝ) where
  offset : Fin 4 → ℝ
  slope : Fin 4 → ℝ
  radius : Fin 4 → ℝ
  pairOffset : Fin 3 → ℝ
  pairSlope : Fin 3 → ℝ
  pairLower : Fin 3 → ℝ
  pairUpper : Fin 3 → ℝ
  offset_le : ∀ i, offset i+radius i ≤ (1-p)*|cubeAnchor e lo hi i|^p
  slope_le : ∀ i, |slope i-p*signedPower (p-1) (cubeAnchor e lo hi i)|≤radius i
  pair_lower : ∀ j, |pairLower j|^p ≤ pairOffset j+pairSlope j*pairLower j
  pair_upper : ∀ j, |pairUpper j|^p ≤ pairOffset j+pairSlope j*pairUpper j
  pair_range : ∀ k j,
    pairLower j*cubePairMass e (cornerCoordinate lo hi k) j ≤ cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j ≤ pairUpper j*cubePairMass e (cornerCoordinate lo hi k) j
  vertex_gap : ∀ k,
    gap ≤ (∑ i, relativeCoeff c i*(offset i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      slope i*cubePositiveValue e (cornerCoordinate lo hi k) i)) -
      ∑ j, (pairOffset j*cubePairMass e (cornerCoordinate lo hi k) j+
        pairSlope j*cubePairValue e (cornerCoordinate lo hi k) j)

private theorem nonnegative_relativeCoeff {c : ℝ} (hc : c ∈ Icc 0 1) (i : Fin 4) :
    0 ≤ relativeCoeff c i := by
  fin_cases i <;> simp [relativeCoeff] <;> linarith [hc.1,hc.2]

theorem supported_cube_endpoint {p e c g : ℝ} {lo hi t : Fin 4 → ℝ}
    (hp : 2 < p) (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1)
    (hn : NormalizedCube e lo hi) (h : EndpointSupport e c p g lo hi) :
    g ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have blend := cornerWeight_nonnegative ht
  have norm := normalized_cube_positive ht hn
  have normCenter := normalized_cube_positive (t := fun _ ↦ 1/2) (fun _ ↦ by norm_num) hn
  have lower i := perspective_linear_lower hp (normCenter i).1 (norm i).1 (norm i).2
    (h.offset_le i) (h.slope_le i)
  have upper j := by
    have bound := average_ratio blend (cornerWeight_total t)
      (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j)
      (fun k ↦ ⟨(hn.2 k j).1,(h.pair_range k j).1,(h.pair_range k j).2⟩)
    exact perspective_linear_upper (by linarith : 1≤p) bound.1
      ((le_div_iff₀ bound.1).mpr bound.2.1) ((div_le_iff₀ bound.1).mpr bound.2.2)
      (h.pair_lower j) (h.pair_upper j)
  exact linear_gap_of_vertices blend (cornerWeight_total t) (nonnegative_relativeCoeff hc)
    (cubePositiveMass_mix e lo hi t) (cubePositiveValue_mix e lo hi t)
    (cubePairMass_mix e lo hi t) (cubePairValue_mix e lo hi t) lower upper h.vertex_gap

theorem supported_cube {p e c q₀ q₁ : ℝ} {lo hi t : Fin 4 → ℝ}
    (hq₀ : (27/10:ℝ)≤q₀) (hq₁ : q₀<q₁) (hp : p ∈ Icc q₀ q₁)
    (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1) (hn : NormalizedCube e lo hi)
    (h₀ : EndpointSupport e c q₀ ((q₁-q₀)^2/50) lo hi)
    (h₁ : EndpointSupport e c q₁ ((q₁-q₀)^2/50) lo hi) :
    0 ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have norm := normalized_cube_positive ht hn
  have normPair := normalized_cube_pair ht hn
  refine perspective_gap_of_exponents hq₀ hq₁ hp
    (fun i ↦ mul_nonneg (nonnegative_relativeCoeff hc i) (norm i).1.le) (fun j ↦ (normPair j).1.le)
    (fun i ↦ by rw [abs_div,abs_of_pos (norm i).1]; exact (div_le_one (norm i).1).2 (norm i).2)
    (fun j ↦ by rw [abs_div,abs_of_pos (normPair j).1]; exact (div_le_one (normPair j).1).2 (normPair j).2)
    (relative_coeff_total ..).le ?_ ?_
  · exact supported_cube_endpoint (by linarith) hc ht hn h₀
  · exact supported_cube_endpoint (by linarith) hc ht hn h₁


def CoveredBox (e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
    (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem coveredBox_of_support {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (hInt : ∀ i, lo i<hi i) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  let t i := (u i-lo i)/(hi i-lo i)
  have ht : ∀ i, t i ∈ Icc 0 1 := fun i ↦ ⟨
    div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr (hInt i).le),
    (div_le_one (sub_pos.mpr (hInt i))).2 (sub_le_sub_right (hu i).2 _)⟩
  have same : mixedCoordinate lo hi t=u := by
    funext i
    dsimp [mixedCoordinate,t]
    field_simp [ne_of_gt (sub_pos.mpr (hInt i))]
    ring
  have gate := supported_cube (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hp hc ht h
    (by norm_num; exact hL) (by norm_num; exact hU)
  rwa [same] at gate

theorem coveredBox_split {e c midpoint : ℝ} {lo hi : Fin 4 → ℝ} (axis : Fin 4)
    (hL : CoveredBox e c lo (Function.update hi axis midpoint))
    (hU : CoveredBox e c (Function.update lo axis midpoint) hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  rcases le_total (u axis) midpoint with lower | upper
  · apply hL p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨(hu axis).1,by simpa using lower⟩
    · simpa [Function.update_of_ne h] using hu i
  · apply hU p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨by simpa using upper,(hu axis).2⟩
    · simpa [Function.update_of_ne h] using hu i


end HlawkaDualHalfFar
end

section
open HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfFarRational

def realVector {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

@[simp] theorem cast_corner (lo hi : Fin 4 → ℚ) (k : Corner) :
    realVector (cornerCoordinate lo hi k)=cornerCoordinate (realVector lo) (realVector hi) k := by
  funext i
  rcases k with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> rfl

@[simp] theorem cast_pos_mass (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveMass e u i : ℚ) : ℝ)=cubePositiveMass (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveMass,positiveProfile,lightMass,realVector]

@[simp] theorem cast_pos_value (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveValue e u i : ℚ) : ℝ)=cubePositiveValue (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveValue,positiveProfile,lightValue,lightMass,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_pair_mass (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairMass e u j : ℚ) : ℝ)=cubePairMass (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairMass,pairedProfile,lightMass,realVector]

@[simp] theorem cast_pair_value (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairValue e u j : ℚ) : ℝ)=cubePairValue (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairValue,pairedProfile,lightValue,lightMass,ray,realVector]

@[simp] theorem cast_relative_coeff (c : ℚ) (i : Fin 4) :
    ((relativeCoeff c i : ℚ) : ℝ)=relativeCoeff (c:ℝ) i := by
  fin_cases i <;> simp [relativeCoeff]

@[simp] theorem cast_anchor (e : ℚ) (lo hi : Fin 4 → ℚ) (i : Fin 4) :
    ((cubeAnchor e lo hi i : ℚ) : ℝ)=cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i := by
  unfold cubeAnchor
  simp only [Rat.cast_div,cast_pos_mass,cast_pos_value]
  have eq : realVector (mixedCoordinate lo hi (fun _ ↦ 1/2)) =
      mixedCoordinate (realVector lo) (realVector hi) (fun _ ↦ 1/2) := by
    funext k
    simp [realVector,mixedCoordinate]
  rw [eq]

def RationalCube (e : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  (∀ k i, 0<cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i|≤cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0<cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j|≤cubePairMass e (cornerCoordinate lo hi k) j)

theorem normalized_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ}
    (h : RationalCube e lo hi) : NormalizedCube (e:ℝ) (realVector lo) (realVector hi) := by
  constructor
  · intro k i
    have a : (0:ℝ)<((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).1
    have b : |((cubePositiveValue e (cornerCoordinate lo hi k) i:ℚ):ℝ)|≤
        ((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).2
    simpa only [cast_pos_mass,cast_pos_value,cast_corner] using And.intro a b
  · intro k j
    have a : (0:ℝ)<((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).1
    have b : |((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)|≤
        ((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).2
    simpa only [cast_pair_mass,cast_pair_value,cast_corner] using And.intro a b

def RationalPairRange (e : ℚ) (lo hi : Fin 4 → ℚ) (pl pu : Fin 3 → ℚ) : Prop :=
  ∀ k j, pl j*cubePairMass e (cornerCoordinate lo hi k) j≤cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j≤pu j*cubePairMass e (cornerCoordinate lo hi k) j

theorem pair_range_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ} {pl pu : Fin 3 → ℚ}
    (h : RationalPairRange e lo hi pl pu) (k : Corner) (j : Fin 3) :
    realVector pl j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j ∧
    cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      realVector pu j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j := by
  have a : ((pl j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).1
  have b : ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pu j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).2
  simpa only [Rat.cast_mul,cast_pair_mass,cast_pair_value,cast_corner,realVector] using And.intro a b

def RationalVertexGap (e c g : ℚ) (lo hi a b : Fin 4 → ℚ) (d f : Fin 3 → ℚ) : Prop :=
  ∀ k, g ≤ (∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
    b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
    ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j)

theorem vertex_gap_of_rational {e c g : ℚ} {lo hi a b : Fin 4 → ℚ} {d f : Fin 3 → ℚ}
    (h : RationalVertexGap e c g lo hi a b d f) (k : Corner) :
    (g:ℝ) ≤ (∑ i, relativeCoeff (c:ℝ) i*(realVector a i*
        cubePositiveMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i+
      realVector b i*cubePositiveValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i))-
    ∑ j, (realVector d j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j+
      realVector f j*cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j) := by
  have bound : (g:ℝ) ≤ ((∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
      ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j) : ℚ) := by
    exact_mod_cast h k
  simpa only [Rat.cast_sub,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,cast_relative_coeff,
    cast_pos_mass,cast_pos_value,cast_pair_mass,cast_pair_value,cast_corner,realVector] using bound


structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)

private theorem absolute_affine_bound {a b l u x r : ℝ} (h : l≤x ∧ x≤u)
    (hl : |b-a*l|≤r) (hu : |b-a*u|≤r) : |b-a*x|≤r := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 a with ha | ha
  · have hL := mul_le_mul_of_nonneg_left h.1 ha
    have hU := mul_le_mul_of_nonneg_left h.2 ha
    exact ⟨by linarith [hu.1],by linarith [hl.2]⟩
  · have hL := mul_le_mul_of_nonpos_left h.1 ha
    have hU := mul_le_mul_of_nonpos_left h.2 ha
    exact ⟨by linarith [hl.1],by linarith [hu.2]⟩

def signedSlope (q x : ℚ) : ℚ := if 0≤x then q else -q

private theorem signedSlope_cast {q x : ℚ} {p : ℝ} (hp : (q:ℝ)=p) :
    p*HlawkaTwoPlusTwo.signedPower (p-1) (x:ℝ) = (signedSlope q x:ℝ)*|(x:ℝ)|^(p-1) := by
  by_cases hx : 0≤x
  · have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx',abs_of_nonneg hx',hp]
  · have hx' : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx'.not_ge,abs_of_neg hx',hp]

structure EndpointData where
  offset : Fin 4 → ℚ
  slope : Fin 4 → ℚ
  radius : Fin 4 → ℚ
  pairOffset : Fin 3 → ℚ
  pairSlope : Fin 3 → ℚ
  pairLower : Fin 3 → ℚ
  pairUpper : Fin 3 → ℚ
  anchorPowers : Fin 4 → PowerBounds
  anchorSlopes : Fin 4 → PowerBounds
  lowerPowers : Fin 3 → PowerBounds
  upperPowers : Fin 3 → PowerBounds

def EndpointData.valid (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  let q : ℚ := (n:ℚ)/den
  (∀ i,
    let x := cubeAnchor e lo hi i
    let a := signedSlope q x
    (d.anchorPowers i).valid |x| n den ∧ (d.anchorSlopes i).valid |x| (n-den) den ∧
    d.offset i+d.radius i≤(1-q)*(d.anchorPowers i).upper ∧
    |d.slope i-a*(d.anchorSlopes i).lower|≤d.radius i ∧
    |d.slope i-a*(d.anchorSlopes i).upper|≤d.radius i) ∧
  (∀ j,
    (d.lowerPowers j).valid |d.pairLower j| n den ∧ (d.upperPowers j).valid |d.pairUpper j| n den ∧
    (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j ∧
    (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j) ∧
  RationalPairRange e lo hi d.pairLower d.pairUpper ∧
  RationalVertexGap e c g lo hi d.offset d.slope d.pairOffset d.pairSlope

noncomputable def EndpointData.sound {d : EndpointData} {n den : ℕ} {e c g : ℚ} {lo hi : Fin 4 → ℚ}
    (hden : 0<den) (hn : den≤n) (h : d.valid n den e c g lo hi) :
    EndpointSupport (e:ℝ) (c:ℝ) ((n:ℝ)/den) (g:ℝ) (realVector lo) (realVector hi) := by
  let q : ℚ := (n:ℚ)/den
  let p : ℝ := (n:ℝ)/den
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hp : 1≤p := (le_div_iff₀ hden').2 (by simpa only [one_mul] using (show (den:ℝ)≤n by exact_mod_cast hn))
  have hq : (q:ℝ)=p := by simp [q,p]
  have exponent : ((↑(n-den) : ℝ)/den)=p-1 := by
    rw [Nat.cast_sub hn]
    dsimp [p]
    field_simp [hden'.ne']
  refine {
    offset := realVector d.offset, slope := realVector d.slope, radius := realVector d.radius,
    pairOffset := realVector d.pairOffset, pairSlope := realVector d.pairSlope,
    pairLower := realVector d.pairLower, pairUpper := realVector d.pairUpper,
    offset_le := ?_, slope_le := ?_, pair_lower := ?_, pair_upper := ?_,
    pair_range := pair_range_of_rational h.2.2.1,
    vertex_gap := vertex_gap_of_rational h.2.2.2 }
  · intro i
    have fits := h.1 i
    have power := (PowerBounds.sound hden fits.1).2
    simp only [Rat.cast_abs,cast_anchor] at power
    have offset : ((d.offset i+d.radius i:ℚ):ℝ)≤(((1-q)*(d.anchorPowers i).upper:ℚ):ℝ) := by
      exact_mod_cast fits.2.2.1
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,hq] at offset
    exact offset.trans (mul_le_mul_of_nonpos_left power (sub_nonpos.mpr hp))
  · intro i
    have fits := h.1 i
    let a := signedSlope q (cubeAnchor e lo hi i)
    have power := PowerBounds.sound hden fits.2.1
    simp only [Rat.cast_abs,cast_anchor,exponent] at power
    have lower : |((d.slope i-a*(d.anchorSlopes i).lower:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.1
    have upper : |((d.slope i-a*(d.anchorSlopes i).upper:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.2
    simp only [Rat.cast_sub,Rat.cast_mul] at lower upper
    have form := signedSlope_cast (x := cubeAnchor e lo hi i) hq
    rw [cast_anchor] at form
    change |(d.slope i:ℝ)-p*HlawkaTwoPlusTwo.signedPower (p-1)
      (cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i)|≤(d.radius i:ℝ)
    rw [form]
    exact absolute_affine_bound power lower upper
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j := fits.2.2.1
    exact power.trans (by change ((d.lowerPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairLower j:ℝ); exact_mod_cast cap)
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.2.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j := fits.2.2.2
    exact power.trans (by change ((d.upperPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairUpper j:ℝ); exact_mod_cast cap)


inductive CertificateTree where
  | cell (lower upper : EndpointData)
  | split (axis : Fin 4) (midpoint : ℚ) (lower upper : CertificateTree)

def CertificateTree.valid (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Prop
  | .cell eL eU => (∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
      eL.valid 27 10 e c (1/20000) lo hi ∧ eU.valid 11 4 e c (1/20000) lo hi
  | .split axis midpoint eL eU =>
      CertificateTree.valid e c lo (Function.update hi axis midpoint) eL ∧
      CertificateTree.valid e c (Function.update lo axis midpoint) hi eU

instance (e : ℚ) (lo hi : Fin 4 → ℚ) : Decidable (RationalCube e lo hi) := by
  unfold RationalCube
  infer_instance

instance (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) :
    Decidable (d.valid n den e c g lo hi) := by
  unfold EndpointData.valid PowerBounds.valid RationalPairRange RationalVertexGap
  infer_instance

private def decideTree (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) :
    Decidable (tree.valid e c lo hi) :=
  match tree with
  | .cell lower upper => by
      change Decidable ((∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
        lower.valid 27 10 e c (1/20000) lo hi ∧ upper.valid 11 4 e c (1/20000) lo hi)
      infer_instance
  | .split axis midpoint lower upper => by
      change Decidable (lower.valid e c lo (Function.update hi axis midpoint) ∧
        upper.valid e c (Function.update lo axis midpoint) hi)
      letI := decideTree e c lo (Function.update hi axis midpoint) lower
      letI := decideTree e c (Function.update lo axis midpoint) hi upper
      infer_instance
termination_by structural tree

instance (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) : Decidable (tree.valid e c lo hi) :=
  decideTree e c lo hi tree

@[simp] theorem realVector_update {n : ℕ} (m : Fin n → ℚ) (axis : Fin n) (v : ℚ) :
    realVector (Function.update m axis v)=Function.update (realVector m) axis (v:ℝ) := by
  funext i
  by_cases h : i=axis
  · subst i; simp [realVector]
  · simp [realVector,Function.update_of_ne h]

theorem CertificateTree.sound {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.valid e c lo hi) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    rcases h with ⟨positive,norm,checkLow,checkHigh⟩
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact coveredBox_of_support hc (fun i ↦ Rat.cast_lt.mpr (positive i))
      (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := h
    apply coveredBox_split axis (midpoint := (midpoint:ℝ))
    · simpa only [realVector_update] using ihL hL
    · simpa only [realVector_update] using ihU hU


theorem covered_rational_split {e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredBox (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  apply coveredBox_split axis (midpoint := (midpoint:ℝ))
  · simpa only [realVector_update] using hL
  · simpa only [realVector_update] using hU


def CertificateTree.check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper =>
      decide (∀ i, lo i<hi i) && decide (RationalCube e lo hi) &&
        decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
      CertificateTree.check e c lo (Function.update hi axis midpoint) lower &&
      CertificateTree.check e c (Function.update lo axis midpoint) hi upper

theorem CertificateTree.valid_of_check {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (h : tree.check e c lo hi=true) : tree.valid e c lo hi := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simpa [CertificateTree.check,CertificateTree.valid,Bool.and_eq_true_iff,and_assoc] using h
  | split axis midpoint lower upper ihL ihU =>
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨ihL both.1,ihU both.2⟩

theorem CertificateTree.sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.check e c lo hi=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) :=
  CertificateTree.sound hc (CertificateTree.valid_of_check h)


end HlawkaDualHalfFarRational
end

section
namespace HlawkaHalfFarEta12CoverPart031
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (3/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-20580851688763/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (254441114982261/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1642110699138227/7915000000000000 : ℚ), (-105842143362529/255000000000000 : ℚ), (-12686909359431/12500000000000 : ℚ)]
          pairSlope := ![(9641169088701/12367187500000 : ℚ), (113347555889/99609375000 : ℚ), (9997380829881/5078125000000 : ℚ)]
          pairLower := ![(45/136 : ℚ), (1/2 : ℚ), (143/192 : ℚ)]
          pairUpper := ![(199/320 : ℚ), (179/256 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3026595836581/10000000000000 : ℚ),(1513297918291/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4711872499671/10000000000000 : ℚ),(588984062459/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(504799289061/10000000000000 : ℚ),(252399644531/5000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(4513297729613/10000000000000 : ℚ),(2256648864807/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-41444844164973/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (101392132198313/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-407366091596641/1978750000000000 : ℚ), (-35405047857043/85000000000000 : ℚ), (-3234751230493/3125000000000 : ℚ)]
          pairSlope := ![(1895989154379/2473437500000 : ℚ), (375315417609/332031250000 : ℚ), (5044942072101/2539062500000 : ℚ)]
          pairLower := ![(45/136 : ℚ), (1/2 : ℚ), (143/192 : ℚ)]
          pairUpper := ![(199/320 : ℚ), (179/256 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1480173005891/5000000000000 : ℚ),(2960346011783/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4608733281741/10000000000000 : ℚ),(2304366640871/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(477641897383/10000000000000 : ℚ),(59705237173/1250000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(4447292807251/10000000000000 : ℚ),(1111823201813/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-27395353155107/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (304646243954607/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-360459365357051/990000000000000 : ℚ), (-105842143362529/255000000000000 : ℚ), (-271022493167/191406250000 : ℚ)]
          pairSlope := ![(13378226807819/12375000000000 : ℚ), (113347555889/99609375000 : ℚ), (462428743167/191406250000 : ℚ)]
          pairLower := ![(59/136 : ℚ), (1/2 : ℚ), (335/384 : ℚ)]
          pairUpper := ![(29/40 : ℚ), (179/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4028728405161/10000000000000 : ℚ),(2014364202581/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(564159711027/1000000000000 : ℚ),(5641597110271/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(6917141712219/10000000000000 : ℚ),(345857085611/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-55460569190303/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (122043047884593/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16416352056683/45000000000000 : ℚ), (-35405047857043/85000000000000 : ℚ), (-1390402129483/957031250000 : ℚ)]
          pairSlope := ![(241382574983/225000000000 : ℚ), (375315417609/332031250000 : ℚ), (2347433379483/957031250000 : ℚ)]
          pairLower := ![(59/136 : ℚ), (1/2 : ℚ), (335/384 : ℚ)]
          pairUpper := ![(29/40 : ℚ), (179/256 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3961469227877/10000000000000 : ℚ),(1980734613939/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5547411267481/10000000000000 : ℚ),(2773705633741/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1374017765471/2000000000000 : ℚ),(1717522206839/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-96082203642157/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (48737177228241/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14770535699137933/64670000000000000 : ℚ), (-169767057274613/490000000000000 : ℚ), (-161735247018443/173750000000000 : ℚ)]
          pairSlope := ![(3330077617184053/4041875000000000 : ℚ), (12523784836167/12250000000000 : ℚ), (10791360375249/5769042968750 : ℚ)]
          pairLower := ![(405/1168 : ℚ), (53/116 : ℚ), (17/24 : ℚ)]
          pairUpper := ![(97/152 : ℚ), (155/232 : ℚ), (3689/4096 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353243395743/1250000000000 : ℚ),(565189433189/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4512701595207/10000000000000 : ℚ),(564087699401/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(114567881583/2000000000000 : ℚ),(143209851979/2500000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1486880272517/5000000000000 : ℚ),(594752109007/2000000000000 : ℚ)⟩, ⟨(3365720328687/10000000000000 : ℚ),(210357520543/625000000000 : ℚ)⟩, ⟨(150768809393/200000000000 : ℚ),(7538440469651/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-38648126390479/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (96983012121919/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14680791459667523/64670000000000000 : ℚ), (-21228368391129/61250000000000 : ℚ), (-1317598258579317/1390000000000000 : ℚ)]
          pairSlope := ![(3279459629758593/4041875000000000 : ℚ), (62014129992777/61250000000000 : ℚ), (5437725065976/2884521484375 : ℚ)]
          pairLower := ![(405/1168 : ℚ), (53/116 : ℚ), (17/24 : ℚ)]
          pairUpper := ![(97/152 : ℚ), (155/232 : ℚ), (3689/4096 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2760580456461/10000000000000 : ℚ),(1380290228231/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2204159366407/5000000000000 : ℚ),(881663746563/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(108658446569/2000000000000 : ℚ),(271646116423/5000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(181732424149/625000000000 : ℚ),(581543757277/2000000000000 : ℚ)⟩, ⟨(1649264138683/5000000000000 : ℚ),(3298528277367/10000000000000 : ℚ)⟩, ⟨(468693534197/625000000000 : ℚ),(7499096547153/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-134212836279841/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (300761200175373/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-116413960025281/286406250000000 : ℚ), (-169767057274613/490000000000000 : ℚ), (-1204726899469/875000000000 : ℚ)]
          pairSlope := ![(660440086453591/572812500000000 : ℚ), (12523784836167/12250000000000 : ℚ), (2079726899469/875000000000 : ℚ)]
          pairLower := ![(1069/2336 : ℚ), (53/116 : ℚ), (41/48 : ℚ)]
          pairUpper := ![(227/304 : ℚ), (155/232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(394743636117/1000000000000 : ℚ),(3947436361171/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5569651855099/10000000000000 : ℚ),(55696518551/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(605805406141/5000000000000 : ℚ),(1211610812283/10000000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(3365720328687/10000000000000 : ℚ),(210357520543/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-10864194271229/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (120441202963499/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3272150451894923/8019375000000000 : ℚ), (-21228368391129/61250000000000 : ℚ), (-617751442997/437500000000 : ℚ)]
          pairSlope := ![(2298054755513287/2004843750000000 : ℚ), (62014129992777/61250000000000 : ℚ), (1055251442997/437500000000 : ℚ)]
          pairLower := ![(1069/2336 : ℚ), (53/116 : ℚ), (41/48 : ℚ)]
          pairUpper := ![(227/304 : ℚ), (155/232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194003469129/500000000000 : ℚ),(3880069382581/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(342162508419/625000000000 : ℚ),(1094920026941/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1165167557033/10000000000000 : ℚ),(582583778517/5000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(1649264138683/5000000000000 : ℚ),(3298528277367/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 1 (5/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-144382179727777/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (314915017305231/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1391272798136589/3410000000000000 : ℚ), (-81146761259701/130000000000000 : ℚ), (-611705482655433/530000000000000 : ℚ)]
          pairSlope := ![(48661430378581/42625000000000 : ℚ), (147900629051/101562500000 : ℚ), (8807914407189/4140625000000 : ℚ)]
          pairLower := ![(129/272 : ℚ), (17/28 : ℚ), (307/384 : ℚ)]
          pairUpper := ![(29/40 : ℚ), (25/32 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2123267348937/5000000000000 : ℚ),(33972277583/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2915879789863/5000000000000 : ℚ),(5831759579727/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(266861653471/2000000000000 : ℚ),(333577066839/2500000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(1092972673007/2000000000000 : ℚ),(1366215841259/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-11703195545991/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (126279846567237/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-698132217440731/1705000000000000 : ℚ), (-246082883190101/390000000000000 : ℚ), (-625287908587129/530000000000000 : ℚ)]
          pairSlope := ![(48353928450851/42625000000000 : ℚ), (17755513965791/12187500000000 : ℚ), (8909147501823/4140625000000 : ℚ)]
          pairLower := ![(129/272 : ℚ), (17/28 : ℚ), (307/384 : ℚ)]
          pairUpper := ![(29/40 : ℚ), (25/32 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(835942538999/2000000000000 : ℚ),(1044928173749/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5739993025783/10000000000000 : ℚ),(717499128223/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(321364001113/2500000000000 : ℚ),(1285456004453/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(1080810763897/2000000000000 : ℚ),(2702026909743/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-35095641227883/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (356064798526659/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-637441682132611/1110000000000000 : ℚ), (-81146761259701/130000000000000 : ℚ), (-2218753263743/1503906250000 : ℚ)]
          pairSlope := ![(4863707382811/3468750000000 : ℚ), (147900629051/101562500000 : ℚ), (3722659513743/1503906250000 : ℚ)]
          pairLower := ![(151/272 : ℚ), (17/28 : ℚ), (691/768 : ℚ)]
          pairUpper := ![(4/5 : ℚ), (25/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5161123709981/10000000000000 : ℚ),(2580561854991/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1648448141327/2500000000000 : ℚ),(6593792565309/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(7518226990837/10000000000000 : ℚ),(3759113495419/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2737240575977/5000000000000 : ℚ),(1094896230391/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-71376090106199/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (143297433051531/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-120679165639387/208125000000000 : ℚ), (-246082883190101/390000000000000 : ℚ), (-911267477891/601562500000 : ℚ)]
          pairSlope := ![(11667632373581/8325000000000 : ℚ), (17755513965791/12187500000000 : ℚ), (1512829977891/601562500000 : ℚ)]
          pairLower := ![(151/272 : ℚ), (17/28 : ℚ), (691/768 : ℚ)]
          pairUpper := ![(4/5 : ℚ), (25/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5098292150441/10000000000000 : ℚ),(2549146075221/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20354749013/31250000000 : ℚ),(6513519684161/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(3739308351757/5000000000000 : ℚ),(1495723340703/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1082748173763/2000000000000 : ℚ),(338358804301/625000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-142551864408607/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (62479102575969/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-122513738364849/272500000000000 : ℚ), (-67852020990551/115000000000000 : ℚ), (-5536541065308363/5110000000000000 : ℚ)]
            pairSlope := ![(41051681561969/34062500000000 : ℚ), (32268621357903/23000000000000 : ℚ), (1277515878909/623779296875 : ℚ)]
            pairLower := ![(209/416 : ℚ), (3/5 : ℚ), (37/48 : ℚ)]
            pairUpper := ![(14/19 : ℚ), (22/29 : ℚ), (1009/1088 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4192701894369/10000000000000 : ℚ),(419270189437/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5785102090367/10000000000000 : ℚ),(45196110081/78125000000 : ℚ)⟩]
            lowerPowers := ![⟨(389747186217/2500000000000 : ℚ),(1558988744869/10000000000000 : ℚ)⟩, ⟨(2517725485491/10000000000000 : ℚ),(629431371373/2500000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4384408123627/10000000000000 : ℚ),(1096102030907/2500000000000 : ℚ)⟩, ⟨(948629529621/2000000000000 : ℚ),(2371573824053/5000000000000 : ℚ)⟩, ⟨(815845892513/1000000000000 : ℚ),(8158458925131/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-57760529820683/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (125239941500839/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-83742907567329/185300000000000 : ℚ), (-3425686436483/5750000000000 : ℚ), (-5653140258105847/5110000000000000 : ℚ)]
            pairSlope := ![(694496250813859/579062500000000 : ℚ), (6449161186181/4600000000000 : ℚ), (165222295619943/79843750000000 : ℚ)]
            pairLower := ![(209/416 : ℚ), (3/5 : ℚ), (37/48 : ℚ)]
            pairUpper := ![(14/19 : ℚ), (22/29 : ℚ), (1009/1088 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4125752130047/10000000000000 : ℚ),(8058109629/19531250000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2846362306837/5000000000000 : ℚ),(227708984547/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(753122516139/5000000000000 : ℚ),(1506245032279/10000000000000 : ℚ)⟩, ⟨(2454233831569/10000000000000 : ℚ),(245423383157/1000000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(172718829763/400000000000 : ℚ),(1079492686019/2500000000000 : ℚ)⟩, ⟨(4678082516459/10000000000000 : ℚ),(233904125823/500000000000 : ℚ)⟩, ⟨(8127766995823/10000000000000 : ℚ),(507985437239/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-133383104465411/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (299589142504653/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10897165503078963/26129375000000000 : ℚ), (-24252957082391691/45550000000000000 : ℚ), (-7343757649973117/6755000000000000 : ℚ)]
            pairSlope := ![(1503566016423471/1306468750000000 : ℚ), (29294455619363/22241210937500 : ℚ), (54148751817499/26386718750000 : ℚ)]
            pairLower := ![(1137/2336 : ℚ), (133/232 : ℚ), (1681/2176 : ℚ)]
            pairUpper := ![(443/616 : ℚ), (89/121 : ℚ), (475/512 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156921299371/400000000000 : ℚ),(980758121069/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5547947083419/10000000000000 : ℚ),(277397354171/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(57244871153/400000000000 : ℚ),(715560889413/5000000000000 : ℚ)⟩, ⟨(1113145348191/5000000000000 : ℚ),(2226290696383/10000000000000 : ℚ)⟩, ⟨(4981427575293/10000000000000 : ℚ),(2490713787647/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(821206037467/2000000000000 : ℚ),(513253773417/1250000000000 : ℚ)⟩, ⟨(2181737630687/5000000000000 : ℚ),(34907802091/80000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-10795789683523/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (119958070229679/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-175023975775824793/418070000000000000 : ℚ), (-12221973619692469/22775000000000000 : ℚ), (-14997719804125111/13510000000000000 : ℚ)]
            pairSlope := ![(14942794737359489/13064687500000000 : ℚ), (1870090046334851/1423437500000000 : ℚ), (683935774159/329833984375 : ℚ)]
            pairLower := ![(1137/2336 : ℚ), (133/232 : ℚ), (1681/2176 : ℚ)]
            pairUpper := ![(443/616 : ℚ), (89/121 : ℚ), (475/512 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(771127834537/2000000000000 : ℚ),(1927819586343/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2726319777947/5000000000000 : ℚ),(1090527911179/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1380514498863/10000000000000 : ℚ),(86282156179/625000000000 : ℚ)⟩, ⟨(2165210149573/10000000000000 : ℚ),(1082605074787/5000000000000 : ℚ)⟩, ⟨(2458777702039/5000000000000 : ℚ),(4917555404079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1009725437443/2500000000000 : ℚ),(4038901749773/10000000000000 : ℚ)⟩, ⟨(4296974237729/10000000000000 : ℚ),(429697423773/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-179607855921249/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (361318042335429/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22413092598575243/34530000000000000 : ℚ), (-67852020990551/115000000000000 : ℚ), (-225644424371/156250000000 : ℚ)]
            pairSlope := ![(810962993754667/539531250000000 : ℚ), (32268621357903/23000000000000 : ℚ), (381894424371/156250000000 : ℚ)]
            pairLower := ![(497/832 : ℚ), (3/5 : ℚ), (85/96 : ℚ)]
            pairUpper := ![(31/38 : ℚ), (22/29 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2641291998841/5000000000000 : ℚ),(5282583997683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6691074858063/10000000000000 : ℚ),(418192178629/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2487879082059/10000000000000 : ℚ),(124393954103/500000000000 : ℚ)⟩, ⟨(2517725485491/10000000000000 : ℚ),(629431371373/2500000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(144278251723/250000000000 : ℚ),(5771130068921/10000000000000 : ℚ)⟩, ⟨(948629529621/2000000000000 : ℚ),(2371573824053/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-73087309228217/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (145474239549199/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3779520063801131/5755000000000000 : ℚ), (-3425686436483/5750000000000 : ℚ), (-509520078653/343750000000 : ℚ)]
            pairSlope := ![(67679517119201/44960937500000 : ℚ), (6449161186181/4600000000000 : ℚ), (853270078653/343750000000 : ℚ)]
            pairLower := ![(497/832 : ℚ), (3/5 : ℚ), (85/96 : ℚ)]
            pairUpper := ![(31/38 : ℚ), (22/29 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(326282630483/625000000000 : ℚ),(5220522087729/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3306232717027/5000000000000 : ℚ),(1322493086811/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2424604582913/10000000000000 : ℚ),(1212302291457/5000000000000 : ℚ)⟩, ⟨(2454233831569/10000000000000 : ℚ),(245423383157/1000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5712678289109/10000000000000 : ℚ),(571267828911/1000000000000 : ℚ)⟩, ⟨(4678082516459/10000000000000 : ℚ),(233904125823/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-166582974507371/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (344591123979987/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-464485147463939479/785550000000000000 : ℚ), (-24252957082391691/45550000000000000 : ℚ), (-5591773369759/3867187500000 : ℚ)]
            pairSlope := ![(8710987283648881/6137109375000000 : ℚ), (29294455619363/22241210937500 : ℚ), (9458960869759/3867187500000 : ℚ)]
            pairLower := ![(2681/4672 : ℚ), (133/232 : ℚ), (3857/4352 : ℚ)]
            pairUpper := ![(61/77 : ℚ), (89/121 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979899850043/2000000000000 : ℚ),(612437406277/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319065855537/500000000000 : ℚ),(6381317110741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(139515918631/625000000000 : ℚ),(2232254698097/10000000000000 : ℚ)⟩, ⟨(1113145348191/5000000000000 : ℚ),(2226290696383/10000000000000 : ℚ)⟩, ⟨(1804488171341/2500000000000 : ℚ),(1443590537073/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2665849335109/5000000000000 : ℚ),(5331698670219/10000000000000 : ℚ)⟩, ⟨(2181737630687/5000000000000 : ℚ),(34907802091/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-13538538843051/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (138546345945051/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-29322751989754979/49096875000000000 : ℚ), (-12221973619692469/22775000000000000 : ℚ), (-9565814048327/6445312500000 : ℚ)]
            pairSlope := ![(17418606318935437/12274218750000000 : ℚ), (1870090046334851/1423437500000000 : ℚ), (16011126548327/6445312500000 : ℚ)]
            pairLower := ![(2681/4672 : ℚ), (133/232 : ℚ), (3857/4352 : ℚ)]
            pairUpper := ![(61/77 : ℚ), (89/121 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(967038488789/2000000000000 : ℚ),(2417596221973/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(157439029483/250000000000 : ℚ),(6297561179321/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1085559041787/5000000000000 : ℚ),(86844723343/400000000000 : ℚ)⟩, ⟨(2165210149573/10000000000000 : ℚ),(1082605074787/5000000000000 : ℚ)⟩, ⟨(3587253539853/5000000000000 : ℚ),(7174507079707/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5269962829871/10000000000000 : ℚ),(329372676867/625000000000 : ℚ)⟩, ⟨(4296974237729/10000000000000 : ℚ),(429697423773/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-80473736344097/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (217949538369087/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-460315234156499/2761250000000000 : ℚ), (-56054239506383/206800000000000 : ℚ), (-986946193051701/1030000000000000 : ℚ)]
        pairSlope := ![(238314186302049/345156250000000 : ℚ), (17964136526729/20195312500000 : ℚ), (3835596725843/2011718750000 : ℚ)]
        pairLower := ![(85/288 : ℚ), (51/128 : ℚ), (365/512 : ℚ)]
        pairUpper := ![(491/832 : ℚ), (173/272 : ℚ), (117/128 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1183437299177/5000000000000 : ℚ),(473374919671/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(403610256239/1000000000000 : ℚ),(4036102562391/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(370741653441/10000000000000 : ℚ),(185370826721/5000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1203807520319/5000000000000 : ℚ),(2407615040639/10000000000000 : ℚ)⟩, ⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-32263682647067/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (17291215479307/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-227563876488881/1380625000000000 : ℚ), (-279215179178161/1034000000000000 : ℚ), (-100559904914711/103000000000000 : ℚ)]
        pairSlope := ![(5838769233531/8628906250000 : ℚ), (7088946433221/8078125000000 : ℚ), (3867712743401/2011718750000 : ℚ)]
        pairLower := ![(85/288 : ℚ), (51/128 : ℚ), (365/512 : ℚ)]
        pairUpper := ![(491/832 : ℚ), (173/272 : ℚ), (117/128 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2304548760503/10000000000000 : ℚ),(288068595063/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1964910849921/5000000000000 : ℚ),(3929821699843/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(69759394131/2000000000000 : ℚ),(10899905333/312500000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(18759659139/80000000000 : ℚ),(293119674047/1250000000000 : ℚ)⟩, ⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
    )
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-108925548844679/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (263716243740603/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10617300409547909/39350000000000000 : ℚ), (-166288228609981/550000000000000 : ℚ), (-358758419793/252929687500 : ℚ)]
          pairSlope := ![(138780834267801/153710937500000 : ℚ), (2016762123649/2148437500000 : ℚ), (611688107293/252929687500 : ℚ)]
          pairLower := ![(73/192 : ℚ), (59/136 : ℚ), (1789/2048 : ℚ)]
          pairUpper := ![(193/292 : ℚ), (173/272 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3203692613077/10000000000000 : ℚ),(1601846306539/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(305227133959/625000000000 : ℚ),(976726828669/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(91826581719/1250000000000 : ℚ),(734612653753/10000000000000 : ℚ)⟩, ⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(3470779731767/5000000000000 : ℚ),(1388311892707/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-8783230033779/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (105198897443189/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5290764775041137/19675000000000000 : ℚ), (-82964836441611/275000000000000 : ℚ), (-1840561171041/1264648437500 : ℚ)]
          pairSlope := ![(548045960373279/614843750000000 : ℚ), (31876633141363/34375000000000 : ℚ), (3105209608541/1264648437500 : ℚ)]
          pairLower := ![(73/192 : ℚ), (59/136 : ℚ), (1789/2048 : ℚ)]
          pairUpper := ![(193/292 : ℚ), (173/272 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(627373573841/2000000000000 : ℚ),(1568433934603/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4781768065599/10000000000000 : ℚ),(2988605041/6250000000 : ℚ)⟩]
          lowerPowers := ![⟨(174984465417/2500000000000 : ℚ),(699937861669/10000000000000 : ℚ)⟩, ⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(3447395195729/5000000000000 : ℚ),(6894790391459/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-106966603707481/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (260720045780841/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-420669289283753/1390000000000000 : ℚ), (-507506043061/2000000000000 : ℚ), (-661165546567/478515625000 : ℚ)]
          pairSlope := ![(41957111392521/43437500000000 : ℚ), (280929893517/332031250000 : ℚ), (1139681171567/478515625000 : ℚ)]
          pairLower := ![(61/152 : ℚ), (51/128 : ℚ), (877/1024 : ℚ)]
          pairUpper := ![(71/104 : ℚ), (17/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(314607657963/1000000000000 : ℚ),(3146076579631/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4828148995941/10000000000000 : ℚ),(2414074497971/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(3290478242649/5000000000000 : ℚ),(6580956485299/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-43111859643199/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (103968738857951/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1680357664848381/5560000000000000 : ℚ), (-27767278493113/110000000000000 : ℚ), (-2034290438923/1435546875000 : ℚ)]
          pairSlope := ![(664022605200227/695000000000000 : ℚ), (12174947047921/14609375000000 : ℚ), (3469837313923/1435546875000 : ℚ)]
          pairLower := ![(61/152 : ℚ), (51/128 : ℚ), (877/1024 : ℚ)]
          pairUpper := ![(71/104 : ℚ), (17/28 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3079418545941/10000000000000 : ℚ),(1539709272971/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(472585176627/1000000000000 : ℚ),(4725851766271/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1632540671519/2500000000000 : ℚ),(6530162686077/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (5/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (5/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (7/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-129822495221483/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (58905706634937/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13766391783709219/37650000000000000 : ℚ), (-3735499983596207/6910000000000000 : ℚ), (-1076556406306553/930000000000000 : ℚ)]
          pairSlope := ![(312410734013329/294140625000000 : ℚ), (2294310417364673/1727500000000000 : ℚ), (725716424171/340576171875 : ℚ)]
          pairLower := ![(103/224 : ℚ), (76/131 : ℚ), (1641/2048 : ℚ)]
          pairUpper := ![(403/584 : ℚ), (25/34 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3818308682983/10000000000000 : ℚ),(477288585373/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5454232095827/10000000000000 : ℚ),(1363558023957/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(1149566780237/5000000000000 : ℚ),(91965342419/400000000000 : ℚ)⟩, ⟨(2748984568707/5000000000000 : ℚ),(1099593827483/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(459112323631/1250000000000 : ℚ),(3672898589049/10000000000000 : ℚ)⟩, ⟨(272473935617/625000000000 : ℚ),(4359582969873/10000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-52511683499279/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (117872682331239/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2297763332691091/6275000000000000 : ℚ), (-470730976312859/863750000000000 : ℚ), (-1100516431545209/930000000000000 : ℚ)]
          pairSlope := ![(413016276832313/392187500000000 : ℚ), (4578004391944359/3455000000000000 : ℚ), (2936370327053/1362304687500 : ℚ)]
          pairLower := ![(103/224 : ℚ), (76/131 : ℚ), (1641/2048 : ℚ)]
          pairUpper := ![(403/584 : ℚ), (25/34 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3750834535661/10000000000000 : ℚ),(1875417267831/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2678924598437/5000000000000 : ℚ),(1714511743/3200000000 : ℚ)⟩]
          lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(447477611603/2000000000000 : ℚ),(69918376813/312500000000 : ℚ)⟩, ⟨(5437399326373/10000000000000 : ℚ),(2718699663187/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3605400771497/10000000000000 : ℚ),(1802700385749/5000000000000 : ℚ)⟩, ⟨(1073267579383/2500000000000 : ℚ),(4293070317533/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-120651456469903/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (281251085515407/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13274907978050819/39046000000000000 : ℚ), (-742519470861551/1515000000000000 : ℚ), (-2006185697738073/1730000000000000 : ℚ)]
          pairSlope := ![(774508165544457/762617187500000 : ℚ), (236823009133193/189375000000000 : ℚ), (2882941770031/1351562500000 : ℚ)]
          pairLower := ![(257/576 : ℚ), (151/272 : ℚ), (1027/1280 : ℚ)]
          pairUpper := ![(803/1192 : ℚ), (5/7 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3548572249113/10000000000000 : ℚ),(1774286124557/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520835343547/1000000000000 : ℚ),(5208353435471/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(565781486131/5000000000000 : ℚ),(1131562972263/10000000000000 : ℚ)⟩, ⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(5517893064067/10000000000000 : ℚ),(1379473266017/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(344180358537/1000000000000 : ℚ),(3441803585371/10000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-48735940092711/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (112406335165069/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-531073741062967/1561840000000000 : ℚ), (-1494450908571343/3030000000000000 : ℚ), (-2050898243648329/1730000000000000 : ℚ)]
          pairSlope := ![(191735983003077/190654296875000 : ℚ), (3685366475063/2958984375000 : ℚ), (729075082019/337890625000 : ℚ)]
          pairLower := ![(257/576 : ℚ), (151/272 : ℚ), (1027/1280 : ℚ)]
          pairUpper := ![(803/1192 : ℚ), (5/7 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3481138578049/10000000000000 : ℚ),(69622771561/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5109378871139/10000000000000 : ℚ),(255468943557/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(543405793203/5000000000000 : ℚ),(1086811586407/10000000000000 : ℚ)⟩, ⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(109149386507/200000000000 : ℚ),(5457469325351/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1687244617979/5000000000000 : ℚ),(3374489235959/10000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (7/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-156144181113257/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (330832728458487/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-36060727771901799/71930000000000000 : ℚ), (-3735499983596207/6910000000000000 : ℚ), (-1467907186599/993652343750 : ℚ)]
          pairSlope := ![(1442391173524007/1123906250000000 : ℚ), (2294310417364673/1727500000000000 : ℚ), (2461559530349/993652343750 : ℚ)]
          pairLower := ![(239/448 : ℚ), (76/131 : ℚ), (3689/4096 : ℚ)]
          pairUpper := ![(55/73 : ℚ), (25/34 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2296237957547/5000000000000 : ℚ),(918495183019/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(612653200849/1000000000000 : ℚ),(6126532008491/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(1149566780237/5000000000000 : ℚ),(91965342419/400000000000 : ℚ)⟩, ⟨(150768809393/200000000000 : ℚ),(7538440469651/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(72749090019/156250000000 : ℚ),(4655941761217/10000000000000 : ℚ)⟩, ⟨(272473935617/625000000000 : ℚ),(4359582969873/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-63374789825603/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (132855334350497/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7263189857971337/14386000000000000 : ℚ), (-470730976312859/863750000000000 : ℚ), (-1507251109097/993652343750 : ℚ)]
          pairSlope := ![(143792124837991/112390625000000 : ℚ), (4578004391944359/3455000000000000 : ℚ), (2500903452847/993652343750 : ℚ)]
          pairLower := ![(239/448 : ℚ), (76/131 : ℚ), (3689/4096 : ℚ)]
          pairUpper := ![(55/73 : ℚ), (25/34 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4526770701827/10000000000000 : ℚ),(1131692675457/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6038878834113/10000000000000 : ℚ),(3019439417057/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(447477611603/2000000000000 : ℚ),(69918376813/312500000000 : ℚ)⟩, ⟨(468693534197/625000000000 : ℚ),(7499096547153/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2295247563877/5000000000000 : ℚ),(918099025551/2000000000000 : ℚ)⟩, ⟨(1073267579383/2500000000000 : ℚ),(4293070317533/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-28806955163527/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (62887543046541/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1143374523408167/2500600000000000 : ℚ), (-742519470861551/1515000000000000 : ℚ), (-730566893191/494140625000 : ℚ)]
          pairSlope := ![(592332512557233/488398437500000 : ℚ), (236823009133193/189375000000000 : ℚ), (1224707518191/494140625000 : ℚ)]
          pairLower := ![(197/384 : ℚ), (151/272 : ℚ), (2307/2560 : ℚ)]
          pairUpper := ![(109/149 : ℚ), (5/7 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4236316935811/10000000000000 : ℚ),(1059079233953/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5822920652457/10000000000000 : ℚ),(2911460326229/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1649546280527/10000000000000 : ℚ),(103096642533/625000000000 : ℚ)⟩, ⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(7550584963617/10000000000000 : ℚ),(3775292481809/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(859960721481/2000000000000 : ℚ),(2149901803703/5000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-11674515171611/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (126082825150843/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28738733631928821/62515000000000000 : ℚ), (-1494450908571343/3030000000000000 : ℚ), (-34098117831/22460937500 : ℚ)]
          pairSlope := ![(1179058325480619/976796875000000 : ℚ), (3685366475063/2958984375000 : ℚ), (56559055331/22460937500 : ℚ)]
          pairLower := ![(197/384 : ℚ), (151/272 : ℚ), (2307/2560 : ℚ)]
          pairUpper := ![(109/149 : ℚ), (5/7 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(833893940829/2000000000000 : ℚ),(2084734852073/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(716379688357/1250000000000 : ℚ),(5731037506857/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(398851531153/2500000000000 : ℚ),(1595406124613/10000000000000 : ℚ)⟩, ⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(1502280313087/2000000000000 : ℚ),(1877850391359/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(4233120499289/10000000000000 : ℚ),(423312049929/1000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 0 (7/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-4983791308061/8000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (57400862932233/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27616760953235639/71355000000000000 : ℚ), (-170336678121251/352500000000000 : ℚ), (-8588676596660987/7870000000000000 : ℚ)]
          pairSlope := ![(4902438158244133/4459687500000000 : ℚ), (174968084800159/141000000000000 : ℚ), (1580717388257/768554687500 : ℚ)]
          pairLower := ![(2249/4768 : ℚ), (67/122 : ℚ), (793/1024 : ℚ)]
          pairUpper := ![(73/104 : ℚ), (5/7 : ℚ), (297/320 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(916138108099/2500000000000 : ℚ),(3664552432397/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5314894715947/10000000000000 : ℚ),(1328723678987/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(328703003301/2500000000000 : ℚ),(262962402641/2000000000000 : ℚ)⟩, ⟨(99128932371/500000000000 : ℚ),(1982578647421/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3845755822313/10000000000000 : ℚ),(1922877911157/5000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(4087967891571/5000000000000 : ℚ),(8175935783143/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-10071758065479/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (114774037759667/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9228446478110683/23785000000000000 : ℚ), (-685507016403781/1410000000000000 : ℚ), (-8770655127513431/7870000000000000 : ℚ)]
          pairSlope := ![(810947467449171/743281250000000 : ℚ), (217778638672441/176250000000000 : ℚ), (798672365563/384277343750 : ℚ)]
          pairLower := ![(2249/4768 : ℚ), (67/122 : ℚ), (793/1024 : ℚ)]
          pairUpper := ![(73/104 : ℚ), (5/7 : ℚ), (297/320 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(719411290391/2000000000000 : ℚ),(899264112989/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1304250429087/2500000000000 : ℚ),(5217001716349/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1266328332967/10000000000000 : ℚ),(158291041621/1250000000000 : ℚ)⟩, ⟨(962024599673/5000000000000 : ℚ),(1924049199347/10000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(755659554533/2000000000000 : ℚ),(1889148886333/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(4072750442889/5000000000000 : ℚ),(8145500885779/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-104477864200077/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (256884050342709/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-102697267340897697/324410000000000000 : ℚ), (-14441340038432731/36910000000000000 : ℚ), (-6671651352371449/6210000000000000 : ℚ)]
            pairSlope := ![(606198977528913/633613281250000 : ℚ), (77776782115703/72089843750000 : ℚ), (1973649316877/970312500000 : ℚ)]
            pairLower := ![(139/304 : ℚ), (135/256 : ℚ), (497/640 : ℚ)]
            pairUpper := ![(6331/10112 : ℚ), (167/262 : ℚ), (205/224 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(384109794853/1250000000000 : ℚ),(122915134353/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4757112043383/10000000000000 : ℚ),(594639005423/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(252607548511/500000000000 : ℚ),(5052150970221/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(282432832769/1000000000000 : ℚ),(2824328327691/10000000000000 : ℚ)⟩, ⟨(1482146012247/5000000000000 : ℚ),(592858404899/2000000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-42090443704397/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (20478877884333/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2050710030820821/6488200000000000 : ℚ), (-2894018461828393/7382000000000000 : ℚ), (-18162153843143/16560000000000 : ℚ)]
            pairSlope := ![(2396319695371653/2534453125000000 : ℚ), (154236801494087/144179687500000 : ℚ), (3322861958143/1617187500000 : ℚ)]
            pairLower := ![(139/304 : ℚ), (135/256 : ℚ), (497/640 : ℚ)]
            pairUpper := ![(6331/10112 : ℚ), (167/262 : ℚ), (205/224 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1503230132299/5000000000000 : ℚ),(3006460264599/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4654290428257/10000000000000 : ℚ),(2327145214129/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(249433709179/500000000000 : ℚ),(4988674183581/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1379484893443/5000000000000 : ℚ),(2758969786887/10000000000000 : ℚ)⟩, ⟨(362286171707/1250000000000 : ℚ),(2898289373657/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-128675415012037/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (292887303807627/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-849221573090111/1945000000000000 : ℚ), (-2212154242120301/4311875000000000 : ℚ), (-12560360063866913/10890000000000000 : ℚ)]
            pairSlope := ![(70692733558531/60781250000000 : ℚ), (86023917626389/67373046875000 : ℚ), (18068347810457/8507812500000 : ℚ)]
            pairLower := ![(17/32 : ℚ), (303/512 : ℚ), (1033/1280 : ℚ)]
            pairUpper := ![(433/632 : ℚ), (91/131 : ℚ), (13/14 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(946142757441/2500000000000 : ℚ),(756914205953/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27119194797/50000000000 : ℚ),(5423838959401/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(2425862618881/10000000000000 : ℚ),(1212931309441/5000000000000 : ℚ)⟩, ⟨(5605365678911/10000000000000 : ℚ),(87583838733/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(720462207533/2000000000000 : ℚ),(1801155518833/5000000000000 : ℚ)⟩, ⟨(3739204872719/10000000000000 : ℚ),(46740060909/125000000000 : ℚ)⟩, ⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-52039149490171/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (117196586055351/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1705564761746379/3890000000000000 : ℚ), (-35641267968985877/68990000000000000 : ℚ), (-2139779283936941/1815000000000000 : ℚ)]
            pairSlope := ![(70256576628647/60781250000000 : ℚ), (171432416398559/134746093750000 : ℚ), (3045794301893/1417968750000 : ℚ)]
            pairLower := ![(17/32 : ℚ), (303/512 : ℚ), (1033/1280 : ℚ)]
            pairUpper := ![(433/632 : ℚ), (91/131 : ℚ), (13/14 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3717082106439/10000000000000 : ℚ),(92927052661/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(532711754797/1000000000000 : ℚ),(5327117547971/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(2363060472499/10000000000000 : ℚ),(945224189/4000000000 : ℚ)⟩, ⟨(5545599062911/10000000000000 : ℚ),(43324992679/78125000000 : ℚ)⟩]
            upperPowers := ![⟨(441854988707/1250000000000 : ℚ),(3534839909657/10000000000000 : ℚ)⟩, ⟨(458963109061/1250000000000 : ℚ),(3671704872489/10000000000000 : ℚ)⟩, ⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (7/16 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-30833872735327/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (328192043109111/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-72761025877325213/135095000000000000 : ℚ), (-170336678121251/352500000000000 : ℚ), (-816628032433/563964843750 : ℚ)]
          pairSlope := ![(5658540485311337/4221718750000000 : ℚ), (174968084800159/141000000000000 : ℚ), (1380592876183/563964843750 : ℚ)]
          pairLower := ![(5257/9536 : ℚ), (67/122 : ℚ), (1817/2048 : ℚ)]
          pairUpper := ![(10/13 : ℚ), (5/7 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4534393049311/10000000000000 : ℚ),(141699782791/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3038815213973/5000000000000 : ℚ),(6077630427947/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(250388106823/1250000000000 : ℚ),(400620970917/2000000000000 : ℚ)⟩, ⟨(99128932371/500000000000 : ℚ),(1982578647421/10000000000000 : ℚ)⟩, ⟨(7238814247633/10000000000000 : ℚ),(3619407123817/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-62558516626477/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (131763830681131/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-73369947383511657/135095000000000000 : ℚ), (-685507016403781/1410000000000000 : ℚ), (-419110668467/281982421875 : ℚ)]
          pairSlope := ![(282402792824737/211085937500000 : ℚ), (217778638672441/176250000000000 : ℚ), (701093090342/281982421875 : ℚ)]
          pairLower := ![(5257/9536 : ℚ), (67/122 : ℚ), (1817/2048 : ℚ)]
          pairUpper := ![(10/13 : ℚ), (5/7 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2234232736659/5000000000000 : ℚ),(4468465473319/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74865812887/125000000000 : ℚ),(5989265030961/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1944340265973/10000000000000 : ℚ),(972170132987/5000000000000 : ℚ)⟩, ⟨(962024599673/5000000000000 : ℚ),(1924049199347/10000000000000 : ℚ)⟩, ⟨(7195627638631/10000000000000 : ℚ),(899453454829/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-142354872534609/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (312123633325551/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25590810067048513/52170000000000000 : ℚ), (-1545881381579461/3506875000000000 : ℚ), (-1620309302497/1117187500000 : ℚ)]
          pairSlope := ![(825341519840323/652125000000000 : ℚ), (257067147348881/219179687500000 : ℚ), (2737496802497/1117187500000 : ℚ)]
          pairLower := ![(161/304 : ℚ), (135/256 : ℚ), (1137/1280 : ℚ)]
          pairUpper := ![(59/79 : ℚ), (91/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2093454007861/5000000000000 : ℚ),(4186908015723/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2890033641903/5000000000000 : ℚ),(5780067283807/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(444215059117/2500000000000 : ℚ),(1776860236469/10000000000000 : ℚ)⟩, ⟨(3631251598751/5000000000000 : ℚ),(7262503197503/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(454681500923/1000000000000 : ℚ),(4546815009231/10000000000000 : ℚ)⟩, ⟨(3739204872719/10000000000000 : ℚ),(46740060909/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-57679233676397/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (125127740124189/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8587128501179399/17390000000000000 : ℚ), (-4968759944718457/11222000000000000 : ℚ), (-415800111559/279296875000 : ℚ)]
          pairSlope := ![(13707397483371/10868750000000 : ℚ), (255554231841079/219179687500000 : ℚ), (695096986559/279296875000 : ℚ)]
          pairLower := ![(161/304 : ℚ), (135/256 : ℚ), (1137/1280 : ℚ)]
          pairUpper := ![(59/79 : ℚ), (91/131 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2059972631299/5000000000000 : ℚ),(4119945262599/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5687624551099/10000000000000 : ℚ),(56876245511/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(1720909209579/10000000000000 : ℚ),(86045460479/500000000000 : ℚ)⟩, ⟨(7219612053763/10000000000000 : ℚ),(1804903013441/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2240466916229/5000000000000 : ℚ),(4480933832459/10000000000000 : ℚ)⟩, ⟨(458963109061/1250000000000 : ℚ),(3671704872489/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,1/8,1/2] : Fin 4 → ℝ) i) ((![1/2,3/4,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![1/4,1/2,1/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,3/4,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,1/2,1/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,3/4,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart031
end

section
namespace HlawkaHalfFarEta12CoverPart053
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (1/8 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (7/8 : ℚ)) 2 (5/16 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-10455423448063/200000000000000 : ℚ), (-17/10 : ℚ), (-16152193796851/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (60298612326081/200000000000000 : ℚ), (27/10 : ℚ), (79293573267813/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5334765800689/274375000000000 : ℚ), (-79499832851041/917500000000000 : ℚ), (-622697074198729/2045000000000000 : ℚ)]
            pairSlope := ![(791846177749/4287109375000 : ℚ), (1240423513729/2867187500000 : ℚ), (3148514839463/3195312500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (5/19 : ℚ), (31/80 : ℚ)]
            pairUpper := ![(791/2816 : ℚ), (53/128 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(307512454353/10000000000000 : ℚ),(153756227177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95012904687/2000000000000 : ℚ),(118766130859/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1116640969001/10000000000000 : ℚ),(558320484501/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1468399504959/10000000000000 : ℚ),(4588748453/31250000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(324390665867/10000000000000 : ℚ),(81097666467/2500000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-4036344284697/80000000000000 : ℚ), (-7/4 : ℚ), (-6286024275563/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (23032108420739/80000000000000 : ℚ), (11/4 : ℚ), (30532497397501/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-81178971619749/4390000000000000 : ℚ), (-77539368560943/917500000000000 : ℚ), (-124436502283351/409000000000000 : ℚ)]
            pairSlope := ![(1493734863137/8574218750000 : ℚ), (11980065390163/28671875000000 : ℚ), (3116919803051/3195312500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (5/19 : ℚ), (31/80 : ℚ)]
            pairUpper := ![(791/2816 : ℚ), (53/128 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1126212133/39062500000 : ℚ),(288310306049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(449001733967/10000000000000 : ℚ),(28062608373/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(261728504781/2500000000000 : ℚ),(8375312153/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(277568158159/2000000000000 : ℚ),(346960197699/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(152217836577/5000000000000 : ℚ),(60887134631/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-4227639630093/40000000000000 : ℚ), (-17/10 : ℚ), (-1146610062033/8000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (93929428232451/200000000000000 : ℚ), (27/10 : ℚ), (113787352442439/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1370052420221/23750000000000 : ℚ), (-32782010939549/216250000000000 : ℚ), (-36807857699731/92500000000000 : ℚ)]
            pairSlope := ![(50350476603/148437500000 : ℚ), (2042821847289/3378906250000 : ℚ), (1645534896391/1445312500000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (13/38 : ℚ), (29/64 : ℚ)]
            pairUpper := ![(47/128 : ℚ), (31/64 : ℚ), (95/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(310855855153/5000000000000 : ℚ),(621711710307/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421547816923/5000000000000 : ℚ),(843095633847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(434858464039/2500000000000 : ℚ),(1739433856157/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1053586596689/5000000000000 : ℚ),(2107173193379/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(668647612717/10000000000000 : ℚ),(334323806359/5000000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-8267536858193/80000000000000 : ℚ), (-7/4 : ℚ), (-2254985231623/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (36348764703537/80000000000000 : ℚ), (11/4 : ℚ), (44282460501631/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2122724559311/38000000000000 : ℚ), (-10333167062799/69200000000000 : ℚ), (-73871844614873/185000000000000 : ℚ)]
            pairSlope := ![(96583802859/296875000000 : ℚ), (15935309059941/27031250000000 : ℚ), (8176740779/7226562500 : ℚ)]
            pairLower := ![(7/32 : ℚ), (13/38 : ℚ), (29/64 : ℚ)]
            pairUpper := ![(47/128 : ℚ), (31/64 : ℚ), (95/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(147634586753/2500000000000 : ℚ),(590538347013/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161070373687/2000000000000 : ℚ),(201337967109/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1652216577433/10000000000000 : ℚ),(826108288717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201283911371/1000000000000 : ℚ),(2012839113711/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(635977414489/10000000000000 : ℚ),(63597741449/1000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 1 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-31495465516169/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (120737166707997/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-221410819113249/4366000000000000 : ℚ), (-602052100046809/4885000000000000 : ℚ), (-14992797376523/22187500000000 : ℚ)]
            pairSlope := ![(234519382883457/682187500000000 : ℚ), (41679413707199/76328125000000 : ℚ), (1710309875691/1109375000000 : ℚ)]
            pairLower := ![(227/1312 : ℚ), (23/79 : ℚ), (97/160 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (31/64 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(463168610531/5000000000000 : ℚ),(926337221063/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447174691511/2000000000000 : ℚ),(558968364389/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(87669485897/10000000000000 : ℚ),(43834742949/5000000000000 : ℚ)⟩, ⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(2589165010131/10000000000000 : ℚ),(647291252533/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(113101274101/1250000000000 : ℚ),(904810192809/10000000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-12409756075287/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (47069111013331/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-214451702370023/4366000000000000 : ℚ), (-1182453176577619/9770000000000000 : ℚ), (-485783346373871/710000000000000 : ℚ)]
            pairSlope := ![(225331765440173/682187500000000 : ℚ), (81075797042233/152656250000000 : ℚ), (1714100815603/1109375000000 : ℚ)]
            pairLower := ![(227/1312 : ℚ), (23/79 : ℚ), (97/160 : ℚ)]
            pairUpper := ![(23/56 : ℚ), (31/64 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(886411148233/10000000000000 : ℚ),(443205574117/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106975252303/500000000000 : ℚ),(2139505046061/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80306936851/10000000000000 : ℚ),(20076734213/2500000000000 : ℚ)⟩, ⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(1262589930141/5000000000000 : ℚ),(2525179860283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(86543503943/1000000000000 : ℚ),(865435039431/10000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
        )
        (.split 2 (7/32 : ℚ)
          (.cell
            { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-21722516006597/200000000000000 : ℚ)]
              slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (19111195270431/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-1993972709278371/49067500000000000 : ℚ), (-14173408350959/182500000000000 : ℚ), (-1173313052039691/2222500000000000 : ℚ)]
              pairSlope := ![(10759408607101/38333984375000 : ℚ), (9090352497983/22812500000000 : ℚ), (2305855734249/1736328125000 : ℚ)]
              pairLower := ![(487/2720 : ℚ), (5/19 : ℚ), (173/320 : ℚ)]
              pairUpper := ![(483/1408 : ℚ), (233/608 : ℚ), (593/768 : ℚ)]
              anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159724382401/2500000000000 : ℚ),(127779505921/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27649298713/156250000000 : ℚ),(1769555117633/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(96159490683/10000000000000 : ℚ),(24039872671/2500000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(556455046067/10000000000000 : ℚ),(139113761517/2500000000000 : ℚ)⟩, ⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(4974762798543/10000000000000 : ℚ),(310922674909/625000000000 : ℚ)⟩] }
            { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-8500365505727/80000000000000 : ℚ)]
              slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (36996882562563/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-7680133500332587/196270000000000000 : ℚ), (-13790914701737/182500000000000 : ℚ), (-4731205959184769/8890000000000000 : ℚ)]
              pairSlope := ![(82136869454057/306671875000000 : ℚ), (21891026529/57031250000 : ℚ), (4602169707999/3472656250000 : ℚ)]
              pairLower := ![(487/2720 : ℚ), (5/19 : ℚ), (173/320 : ℚ)]
              pairUpper := ![(483/1408 : ℚ), (233/608 : ℚ), (593/768 : ℚ)]
              anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607168964693/10000000000000 : ℚ),(303584482347/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(420419120029/2500000000000 : ℚ),(1681676480117/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(44117425561/5000000000000 : ℚ),(88234851123/10000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(527469447133/10000000000000 : ℚ),(263734723567/5000000000000 : ℚ)⟩, ⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(613856790911/1250000000000 : ℚ),(4910854327289/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-35566006638479/200000000000000 : ℚ)]
              slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (130339870663293/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-305480798757199/3370000000000000 : ℚ), (-3058957221443/21875000000000 : ℚ), (-499669421314561/805000000000000 : ℚ)]
              pairSlope := ![(5863831204797/13164062500000 : ℚ), (12473558735213/21875000000000 : ℚ), (9181670249511/6289062500000 : ℚ)]
              pairLower := ![(581/2176 : ℚ), (13/38 : ℚ), (151/256 : ℚ)]
              pairUpper := ![(27/64 : ℚ), (139/304 : ℚ), (307/384 : ℚ)]
              anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1046059018777/10000000000000 : ℚ),(523029509389/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2413701308579/10000000000000 : ℚ),(120685065429/500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(141438146369/5000000000000 : ℚ),(282876292739/10000000000000 : ℚ)⟩, ⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(1092972673007/2000000000000 : ℚ),(1366215841259/2500000000000 : ℚ)⟩] }
            { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-14045197708399/80000000000000 : ℚ)]
              slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (50927204771663/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-298203052504749/3370000000000000 : ℚ), (-48128421240129/350000000000000 : ℚ), (-252561915465163/402500000000000 : ℚ)]
              pairSlope := ![(1133650013351/2632812500000 : ℚ), (12140246671299/21875000000000 : ℚ), (9187135147221/6289062500000 : ℚ)]
              pairLower := ![(581/2176 : ℚ), (13/38 : ℚ), (151/256 : ℚ)]
              pairUpper := ![(27/64 : ℚ), (139/304 : ℚ), (307/384 : ℚ)]
              anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1003228407741/10000000000000 : ℚ),(501614203871/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1157436472083/5000000000000 : ℚ),(2314872944167/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(4137542233/156250000000 : ℚ),(264802702913/10000000000000 : ℚ)⟩, ⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(1080810763897/2000000000000 : ℚ),(2702026909743/5000000000000 : ℚ)⟩] }
          )
        )
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-805593662803/8000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (91111239422163/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-87690531279/3125000000000 : ℚ), (-668751252166973/6795000000000000 : ℚ), (-89448872504193/250000000000000 : ℚ)]
          pairSlope := ![(24770023541/97656250000 : ℚ), (2563330584191/5308593750000 : ℚ), (10590488293797/9765625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (41/160 : ℚ), (5/12 : ℚ)]
          pairUpper := ![(23/64 : ℚ), (19/41 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(592348281471/10000000000000 : ℚ),(4627720949/78125000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421811293621/2500000000000 : ℚ),(337449034897/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(470326719259/5000000000000 : ℚ),(940653438519/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-7870006941157/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (35226607663423/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4040147498317/150000000000000 : ℚ), (-52346379620351/543600000000000 : ℚ), (-89628293074149/250000000000000 : ℚ)]
          pairSlope := ![(141651882551/585937500000 : ℚ), (39757534794559/84937500000000 : ℚ), (10512885281721/9765625000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (41/160 : ℚ), (5/12 : ℚ)]
          pairUpper := ![(23/64 : ℚ), (19/41 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(281071676469/5000000000000 : ℚ),(562143352939/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(800604719623/5000000000000 : ℚ),(1601209439247/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(450182998617/5000000000000 : ℚ),(180073199447/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-47504176756941/200000000000000 : ℚ), (-17/10 : ℚ), (-20362965695901/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (31278768253749/40000000000000 : ℚ), (27/10 : ℚ), (91745488961739/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-115244659982283/3350000000000000 : ℚ), (-225596794269561/2930000000000000 : ℚ), (-91287130129033/155000000000000 : ℚ)]
            pairSlope := ![(3323272090413/13085937500000 : ℚ), (7311517697171/18312500000000 : ℚ), (3446421496359/2421875000000 : ℚ)]
            pairLower := ![(1/6 : ℚ), (41/160 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(229/704 : ℚ), (16/41 : ℚ), (103/128 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(34929541733/250000000000 : ℚ),(1397181669321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7486384447/125000000000 : ℚ),(598910755761/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2896182245717/10000000000000 : ℚ),(1448091122859/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212373817041/1250000000000 : ℚ),(1698990536329/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-18860459289459/80000000000000 : ℚ), (-7/4 : ℚ), (-1591764085343/16000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (61435573579039/80000000000000 : ℚ), (11/4 : ℚ), (35479067625837/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13830521228283/418750000000000 : ℚ), (-5268424494827/70320000000000 : ℚ), (-92212565928749/155000000000000 : ℚ)]
            pairSlope := ![(12648513032001/52343750000000 : ℚ), (21132534958679/54937500000000 : ℚ), (344630301499/242187500000 : ℚ)]
            pairLower := ![(1/6 : ℚ), (41/160 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(229/704 : ℚ), (16/41 : ℚ), (103/128 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(1347175663531/10000000000000 : ℚ),(336793915883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113697434667/2000000000000 : ℚ),(71060896667/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(1396263035887/5000000000000 : ℚ),(111701042871/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1612684892083/10000000000000 : ℚ),(403171223021/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-64735931103107/200000000000000 : ℚ), (-17/10 : ℚ), (-33912767739411/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (190042368139449/200000000000000 : ℚ), (27/10 : ℚ), (126491593597623/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-82206372167759/1010000000000000 : ℚ), (-465458254557383/3345000000000000 : ℚ), (-23809409845773/35000000000000 : ℚ)]
            pairSlope := ![(525953669031/1262500000000 : ℚ), (1491557382473/2613281250000 : ℚ), (26440835207/17089843750 : ℚ)]
            pairLower := ![(43/168 : ℚ), (43/128 : ℚ), (39/64 : ℚ)]
            pairUpper := ![(13/32 : ℚ), (19/41 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(1903997973619/10000000000000 : ℚ),(95199898681/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39897373811/400000000000 : ℚ),(249358586319/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(3519303113693/10000000000000 : ℚ),(1759651556847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1171218459237/5000000000000 : ℚ),(93697476739/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3154567193/125000000000 : ℚ),(252365375441/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-25849670280501/80000000000000 : ℚ), (-7/4 : ℚ), (-13380525648921/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (75082693666651/80000000000000 : ℚ), (11/4 : ℚ), (9876007280579/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2502808930709/31562500000000 : ℚ), (-915433832756869/6690000000000000 : ℚ), (-6888688490959/10000000000000 : ℚ)]
            pairSlope := ![(3171362301597/7890625000000 : ℚ), (3629597779469/6533203125000 : ℚ), (15143950451/9765625000 : ℚ)]
            pairLower := ![(43/168 : ℚ), (43/128 : ℚ), (39/64 : ℚ)]
            pairUpper := ![(13/32 : ℚ), (19/41 : ℚ), (53/64 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(923202510017/5000000000000 : ℚ),(369281004007/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1866702797/19531250000 : ℚ),(191150366413/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(85321242803/250000000000 : ℚ),(3412849712121/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1122273554611/5000000000000 : ℚ),(2244547109223/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(235742414927/10000000000000 : ℚ),(14733900933/625000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (13/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (13/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-33125855505669/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (124635533494293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47639271747643/758250000000000 : ℚ), (-613325264618483/6215000000000000 : ℚ), (-1038298654019191/1055000000000000 : ℚ)]
            pairSlope := ![(85559624113243/236953125000000 : ℚ), (2241751534379/4855468750000 : ℚ), (3182139079649/1648437500000 : ℚ)]
            pairLower := ![(145/656 : ℚ), (23/79 : ℚ), (59/80 : ℚ)]
            pairUpper := ![(173/448 : ℚ), (53/128 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243572466953/2500000000000 : ℚ),(974289867813/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2308065435079/10000000000000 : ℚ),(57701635877/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(169845185119/10000000000000 : ℚ),(1061532407/62500000000 : ℚ)⟩, ⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(766079499497/10000000000000 : ℚ),(383039749749/5000000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-13064362585957/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (48634314787069/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1848638610409397/30330000000000000 : ℚ), (-1198737303462769/12430000000000000 : ℚ), (-529159437781373/527500000000000 : ℚ)]
            pairSlope := ![(32889515574167/94781250000000 : ℚ), (1355402000097/3034667968750 : ℚ), (3209712269111/1648437500000 : ℚ)]
            pairLower := ![(145/656 : ℚ), (23/79 : ℚ), (59/80 : ℚ)]
            pairUpper := ![(173/448 : ℚ), (53/128 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(466584378069/5000000000000 : ℚ),(933168756139/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2210650672139/10000000000000 : ℚ),(110532533607/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15749850939/1000000000000 : ℚ),(157498509391/10000000000000 : ℚ)⟩, ⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-9775659919721/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (159227165643723/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3458292535188793/28530000000000000 : ℚ), (-246321422020773/1482500000000000 : ℚ), (-5262971353257/5000000000000 : ℚ)]
            pairSlope := ![(236508352348709/445781250000000 : ℚ), (14700825857303/23164062500000 : ℚ), (31404616603/15625000000 : ℚ)]
            pairLower := ![(799/2624 : ℚ), (29/79 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(103/224 : ℚ), (31/64 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(179699630877/1250000000000 : ℚ),(1437597047017/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(368581401953/1250000000000 : ℚ),(943568389/3200000000 : ℚ)⟩]
            lowerPowers := ![⟨(80668495437/2000000000000 : ℚ),(201671238593/5000000000000 : ℚ)⟩, ⟨(668161500331/10000000000000 : ℚ),(167040375083/2500000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-19416274178207/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (62581616052571/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3393368723867033/28530000000000000 : ℚ), (-485969668412777/2965000000000000 : ℚ), (-40818439246177/38000000000000 : ℚ)]
            pairSlope := ![(45953685296477/89156250000000 : ℚ), (5741098079689/9265625000000 : ℚ), (3012763753407/1484375000000 : ℚ)]
            pairLower := ![(799/2624 : ℚ), (29/79 : ℚ), (49/64 : ℚ)]
            pairUpper := ![(103/224 : ℚ), (31/64 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1386876727013/10000000000000 : ℚ),(693438363507/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71115472787/250000000000 : ℚ),(2844618911481/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(380060826693/10000000000000 : ℚ),(190030413347/5000000000000 : ℚ)⟩, ⟨(635506494541/10000000000000 : ℚ),(317753247271/5000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-8606789640403/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (29391757699797/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1553157118923561/15880000000000000 : ℚ), (-613325264618483/6215000000000000 : ℚ), (-1848131441833/1312500000000 : ℚ)]
            pairSlope := ![(233658556073033/496250000000000 : ℚ), (2241751534379/4855468750000 : ℚ), (3160631441833/1312500000000 : ℚ)]
            pairLower := ![(353/1312 : ℚ), (23/79 : ℚ), (139/160 : ℚ)]
            pairUpper := ![(99/224 : ℚ), (53/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1265704358881/10000000000000 : ℚ),(632852179441/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2721459046277/10000000000000 : ℚ),(1360729523139/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(57756430601/2000000000000 : ℚ),(144391076503/5000000000000 : ℚ)⟩, ⟨(357332082797/10000000000000 : ℚ),(178666041399/5000000000000 : ℚ)⟩, ⟨(3419684279083/5000000000000 : ℚ),(6839368558167/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(275730865841/2500000000000 : ℚ),(220584692673/2000000000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-17054415322179/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (57623682345009/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1518605241721269/15880000000000000 : ℚ), (-1198737303462769/12430000000000000 : ℚ), (-948038755711/656250000000 : ℚ)]
            pairSlope := ![(45252281271309/99250000000000 : ℚ), (1355402000097/3034667968750 : ℚ), (1604288755711/656250000000 : ℚ)]
            pairLower := ![(353/1312 : ℚ), (23/79 : ℚ), (139/160 : ℚ)]
            pairUpper := ![(99/224 : ℚ), (53/128 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1218172523011/10000000000000 : ℚ),(304543130753/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2619258288409/10000000000000 : ℚ),(261925828841/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(67608671489/2500000000000 : ℚ),(270434685957/10000000000000 : ℚ)⟩, ⟨(83987964631/2500000000000 : ℚ),(13438074341/400000000000 : ℚ)⟩, ⟨(6791422488577/10000000000000 : ℚ),(3395711244289/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1058801955491/10000000000000 : ℚ),(264700488873/2500000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-59887589191053/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (36190414142271/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2459414923996249/14837500000000000 : ℚ), (-246321422020773/1482500000000000 : ℚ), (-1685713310669/1171875000000 : ℚ)]
            pairSlope := ![(149043907850691/231835937500000 : ℚ), (14700825857303/23164062500000 : ℚ), (2857588310669/1171875000000 : ℚ)]
            pairLower := ![(1823/5248 : ℚ), (29/79 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(57/112 : ℚ), (31/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220174960261/1250000000000 : ℚ),(1761399682089/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209435267027/625000000000 : ℚ),(3350964272433/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(575626360729/10000000000000 : ℚ),(57562636073/1000000000000 : ℚ)⟩, ⟨(668161500331/10000000000000 : ℚ),(167040375083/2500000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-23879232007453/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (71388274365903/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4853881936034811/29675000000000000 : ℚ), (-485969668412777/2965000000000000 : ℚ), (-346017455587/234375000000 : ℚ)]
            pairSlope := ![(291209795868369/463671875000000 : ℚ), (5741098079689/9265625000000 : ℚ), (580392455587/234375000000 : ℚ)]
            pairLower := ![(1823/5248 : ℚ), (29/79 : ℚ), (113/128 : ℚ)]
            pairUpper := ![(57/112 : ℚ), (31/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(852829714551/5000000000000 : ℚ),(1705659429103/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1622460781043/5000000000000 : ℚ),(3244921562087/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(54598450331/1000000000000 : ℚ),(545984503311/10000000000000 : ℚ)⟩, ⟨(635506494541/10000000000000 : ℚ),(317753247271/5000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-30872997580597/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (119229184726713/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7413962327694083/102982500000000000 : ℚ), (-14173408350959/182500000000000 : ℚ), (-6539542964723421/7385000000000000 : ℚ)]
            pairSlope := ![(15807865845211/40227539062500 : ℚ), (9090352497983/22812500000000 : ℚ), (26157734118/14423828125 : ℚ)]
            pairLower := ![(317/1360 : ℚ), (5/19 : ℚ), (111/160 : ℚ)]
            pairUpper := ![(1141/2816 : ℚ), (233/608 : ℚ), (1361/1536 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227007335151/2500000000000 : ℚ),(181605868121/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2207947865309/10000000000000 : ℚ),(220794786531/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(196022062931/10000000000000 : ℚ),(49005515733/2500000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(3726044947853/10000000000000 : ℚ),(1863022473927/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(174458879711/2000000000000 : ℚ),(218073599639/2500000000000 : ℚ)⟩, ⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(7213742830253/10000000000000 : ℚ),(3606871415127/5000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-2431999417349/16000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (46464048572227/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9613858610962399/137310000000000000 : ℚ), (-13790914701737/182500000000000 : ℚ), (-13306676425615619/14770000000000000 : ℚ)]
            pairSlope := ![(8122199657429/21454687500000 : ℚ), (21891026529/57031250000 : ℚ), (5267552189409/2884765625000 : ℚ)]
            pairLower := ![(317/1360 : ℚ), (5/19 : ℚ), (111/160 : ℚ)]
            pairUpper := ![(1141/2816 : ℚ), (233/608 : ℚ), (1361/1536 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(339285633/3906250000 : ℚ),(868571220481/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(528000551957/2500000000000 : ℚ),(2112002207829/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18225563849/1000000000000 : ℚ),(182255638491/10000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(457317954567/1250000000000 : ℚ),(3658543636537/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(166753795999/2000000000000 : ℚ),(208442244999/2500000000000 : ℚ)⟩, ⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(3585122548071/5000000000000 : ℚ),(7170245096143/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-46312885305293/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (153912842361351/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-93595152622303/702000000000000 : ℚ), (-3058957221443/21875000000000 : ℚ), (-159789247719391/166250000000000 : ℚ)]
            pairSlope := ![(3862581120941/6855468750000 : ℚ), (12473558735213/21875000000000 : ℚ), (4945524250803/2597656250000 : ℚ)]
            pairLower := ![(343/1088 : ℚ), (13/38 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(61/128 : ℚ), (139/304 : ℚ), (691/768 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170267960681/1250000000000 : ℚ),(1362143685449/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1425118910753/5000000000000 : ℚ),(2850237821507/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(221496113873/5000000000000 : ℚ),(442992227747/10000000000000 : ℚ)⟩, ⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(675917422219/5000000000000 : ℚ),(1351834844439/10000000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(7518226990837/10000000000000 : ℚ),(3759113495419/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-3675767587959/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (60432543128221/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4423105380533/33750000000000 : ℚ), (-48128421240129/350000000000000 : ℚ), (-9792692274379/10000000000000 : ℚ)]
            pairSlope := ![(1156664684887/2109375000000 : ℚ), (12140246671299/21875000000000 : ℚ), (37491987651/19531250000 : ℚ)]
            pairLower := ![(343/1088 : ℚ), (13/38 : ℚ), (93/128 : ℚ)]
            pairUpper := ![(61/128 : ℚ), (139/304 : ℚ), (691/768 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262554827711/2000000000000 : ℚ),(328193534639/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(549386755711/2000000000000 : ℚ),(686733444639/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(83629473673/2000000000000 : ℚ),(209073684183/5000000000000 : ℚ)⟩, ⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(162831957101/1250000000000 : ℚ),(1302655656809/10000000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(3739308351757/5000000000000 : ℚ),(1495723340703/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-42134785220859/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (145017896811291/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6203167218334071/53915000000000000 : ℚ), (-14173408350959/182500000000000 : ℚ), (-416893359157/306250000000 : ℚ)]
            pairSlope := ![(175419278482349/336968750000000 : ℚ), (9090352497983/22812500000000 : ℚ), (723143359157/306250000000 : ℚ)]
            pairLower := ![(781/2720 : ℚ), (5/19 : ℚ), (271/320 : ℚ)]
            pairUpper := ![(329/704 : ℚ), (233/608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1239258388847/10000000000000 : ℚ),(77453649303/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20980598497/78125000000 : ℚ),(2685516607617/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(344208626683/10000000000000 : ℚ),(86052156671/2500000000000 : ℚ)⟩, ⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(3192141602107/5000000000000 : ℚ),(1276856640843/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(128227963461/1000000000000 : ℚ),(1282279634611/10000000000000 : ℚ)⟩, ⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-16691547564633/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (56840412960441/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12166265023140237/107830000000000000 : ℚ), (-13790914701737/182500000000000 : ℚ), (-2137301050223/1531250000000 : ℚ)]
            pairSlope := ![(170363220318819/336968750000000 : ℚ), (21891026529/57031250000 : ℚ), (3668551050223/1531250000000 : ℚ)]
            pairLower := ![(781/2720 : ℚ), (5/19 : ℚ), (271/320 : ℚ)]
            pairUpper := ![(329/704 : ℚ), (233/608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37257918671/312500000000 : ℚ),(1192253397473/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(516731026913/2000000000000 : ℚ),(1291827567283/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(161694728479/5000000000000 : ℚ),(323389456959/10000000000000 : ℚ)⟩, ⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(395715559361/625000000000 : ℚ),(6331448949777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(246884544139/2000000000000 : ℚ),(154302840087/1250000000000 : ℚ)⟩, ⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-58904372142121/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (179075825299593/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-170386389252393/912500000000000 : ℚ), (-3058957221443/21875000000000 : ℚ), (-238633440841/170898437500 : ℚ)]
            pairSlope := ![(19752241674819/28515625000000 : ℚ), (12473558735213/21875000000000 : ℚ), (409531878341/170898437500 : ℚ)]
            pairLower := ![(791/2176 : ℚ), (13/38 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(17/32 : ℚ), (139/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173248153359/1000000000000 : ℚ),(1732481533591/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3316218987029/10000000000000 : ℚ),(331621898703/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(32536250569/500000000000 : ℚ),(650725011381/10000000000000 : ℚ)⟩, ⟨(552371598711/10000000000000 : ℚ),(69046449839/1250000000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-23479990696957/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (70626413533159/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-134804883827569/730000000000000 : ℚ), (-48128421240129/350000000000000 : ℚ), (-244788849971/170898437500 : ℚ)]
            pairSlope := ![(966937239091/1425781250000 : ℚ), (12140246671299/21875000000000 : ℚ), (415687287471/170898437500 : ℚ)]
            pairLower := ![(791/2176 : ℚ), (13/38 : ℚ), (221/256 : ℚ)]
            pairUpper := ![(17/32 : ℚ), (139/304 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(838571096319/5000000000000 : ℚ),(1677142192639/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1605145762117/5000000000000 : ℚ),(642058304847/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(61861917761/1000000000000 : ℚ),(618619177611/10000000000000 : ℚ)⟩, ⟨(130881823403/2500000000000 : ℚ),(523527293613/10000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-28022841029833/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (112175024745969/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-67683808565199/1266250000000000 : ℚ), (-15978277084767/190000000000000 : ℚ), (-54836365843517/55000000000000 : ℚ)]
            pairSlope := ![(5160842828283/15828125000000 : ℚ), (19829317442071/47500000000000 : ℚ), (9191481156507/4726562500000 : ℚ)]
            pairLower := ![(5/24 : ℚ), (45/164 : ℚ), (143/192 : ℚ)]
            pairUpper := ![(791/2176 : ℚ), (16/41 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412100603379/5000000000000 : ℚ),(824201206759/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2077315273073/10000000000000 : ℚ),(1038657636537/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28952005643/2000000000000 : ℚ),(18095003527/1250000000000 : ℚ)⟩, ⟨(304505679611/10000000000000 : ℚ),(76126419903/2500000000000 : ℚ)⟩, ⟨(4513297729613/10000000000000 : ℚ),(2256648864807/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(32536250569/500000000000 : ℚ),(650725011381/10000000000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-11017620861209/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (43636673545663/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-523719272112591/10130000000000000 : ℚ), (-15568493264803/190000000000000 : ℚ), (-1397647662173/1375000000000 : ℚ)]
            pairSlope := ![(12361863769629/39570312500000 : ℚ), (9562949676271/23750000000000 : ℚ), (9273001953093/4726562500000 : ℚ)]
            pairLower := ![(5/24 : ℚ), (45/164 : ℚ), (143/192 : ℚ)]
            pairUpper := ![(791/2176 : ℚ), (16/41 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6148225927/78125000000 : ℚ),(786972918657/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(991742580583/5000000000000 : ℚ),(1983485161167/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33460051563/2500000000000 : ℚ),(133840206253/10000000000000 : ℚ)⟩, ⟨(8919979421/312500000000 : ℚ),(285439341473/10000000000000 : ℚ)⟩, ⟨(4447292807251/10000000000000 : ℚ),(1111823201813/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(61861917761/1000000000000 : ℚ),(618619177611/10000000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-43026629357357/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (146943051361659/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18176005947361089/167630000000000000 : ℚ), (-54004474609363/365000000000000 : ℚ), (-46410040524921/43600000000000 : ℚ)]
            pairSlope := ![(4043863545519/8185058593750 : ℚ), (26908027424251/45625000000000 : ℚ), (8612985623091/4257812500000 : ℚ)]
            pairLower := ![(197/672 : ℚ), (231/656 : ℚ), (593/768 : ℚ)]
            pairUpper := ![(2393/5440 : ℚ), (19/41 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(158186137343/1250000000000 : ℚ),(253097819749/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170072976113/625000000000 : ℚ),(2721167617809/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91012654659/2500000000000 : ℚ),(364050618637/10000000000000 : ℚ)⟩, ⟨(298594623627/5000000000000 : ℚ),(119437849451/2000000000000 : ℚ)⟩, ⟨(4974762798543/10000000000000 : ℚ),(310922674909/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(272250236531/2500000000000 : ℚ),(8712007569/80000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-3410292229167/16000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (57617330211419/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8898740489188733/83815000000000000 : ℚ), (-106316417336737/730000000000000 : ℚ), (-59212933139041/54500000000000 : ℚ)]
            pairSlope := ![(31362628189053/65480468750000 : ℚ), (26214173357203/45625000000000 : ℚ), (8699199584091/4257812500000 : ℚ)]
            pairLower := ![(197/672 : ℚ), (231/656 : ℚ), (593/768 : ℚ)]
            pairUpper := ![(2393/5440 : ℚ), (19/41 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243592302083/2000000000000 : ℚ),(76122594401/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327371194383/1250000000000 : ℚ),(523793911013/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(342386490977/10000000000000 : ℚ),(171193245489/5000000000000 : ℚ)⟩, ⟨(566822898331/10000000000000 : ℚ),(141705724583/2500000000000 : ℚ)⟩, ⟨(613856790911/1250000000000 : ℚ),(4910854327289/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1045190484009/10000000000000 : ℚ),(104519048401/1000000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-35824091524371/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (130934584225179/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8856961191931/110000000000000 : ℚ), (-15978277084767/190000000000000 : ℚ), (-271022493167/191406250000 : ℚ)]
            pairSlope := ![(11462099040629/27500000000000 : ℚ), (19829317442071/47500000000000 : ℚ), (462428743167/191406250000 : ℚ)]
            pairLower := ![(1/4 : ℚ), (45/164 : ℚ), (335/384 : ℚ)]
            pairUpper := ![(7/17 : ℚ), (16/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210729950143/2000000000000 : ℚ),(263412437679/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37886164417/156250000000 : ℚ),(2424714522689/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(304505679611/10000000000000 : ℚ),(76126419903/2500000000000 : ℚ)⟩, ⟨(6917141712219/10000000000000 : ℚ),(345857085611/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-14149011096119/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (51166425396779/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1725783795077/22000000000000 : ℚ), (-15568493264803/190000000000000 : ℚ), (-1390402129483/957031250000 : ℚ)]
            pairSlope := ![(2764899633929/6875000000000 : ℚ), (9562949676271/23750000000000 : ℚ), (2347433379483/957031250000 : ℚ)]
            pairLower := ![(1/4 : ℚ), (45/164 : ℚ), (335/384 : ℚ)]
            pairUpper := ![(7/17 : ℚ), (16/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1010643649721/10000000000000 : ℚ),(505321824861/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145359163059/625000000000 : ℚ),(465149321789/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(8919979421/312500000000 : ℚ),(285439341473/10000000000000 : ℚ)⟩, ⟨(1374017765471/2000000000000 : ℚ),(1717522206839/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-51917643493061/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (165391336749087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2084323987092069/14470000000000000 : ℚ), (-54004474609363/365000000000000 : ℚ), (-2470401379619/1708984375000 : ℚ)]
            pairSlope := ![(53193232773163/90437500000000 : ℚ), (26908027424251/45625000000000 : ℚ), (4179385754619/1708984375000 : ℚ)]
            pairLower := ![(37/112 : ℚ), (231/656 : ℚ), (1361/1536 : ℚ)]
            pairUpper := ![(41/85 : ℚ), (19/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3053979029/20000000000 : ℚ),(1526989514501/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306280253239/1000000000000 : ℚ),(3062802532391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(251319390681/5000000000000 : ℚ),(502638781363/10000000000000 : ℚ)⟩, ⟨(298594623627/5000000000000 : ℚ),(119437849451/2000000000000 : ℚ)⟩, ⟨(7213742830253/10000000000000 : ℚ),(3606871415127/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(349160673379/2500000000000 : ℚ),(1396642693517/10000000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-20646666529171/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (65077001065967/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1025715985784319/7235000000000000 : ℚ), (-106316417336737/730000000000000 : ℚ), (-724470851653/488281250000 : ℚ)]
            pairSlope := ![(103659294558267/180875000000000 : ℚ), (26214173357203/45625000000000 : ℚ), (1212752101653/488281250000 : ℚ)]
            pairLower := ![(37/112 : ℚ), (231/656 : ℚ), (1361/1536 : ℚ)]
            pairUpper := ![(41/85 : ℚ), (19/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1474761894939/10000000000000 : ℚ),(73738094747/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1479022751499/5000000000000 : ℚ),(2958045502999/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(594449809/12500000000 : ℚ),(475559847201/10000000000000 : ℚ)⟩, ⟨(566822898331/10000000000000 : ℚ),(141705724583/2500000000000 : ℚ)⟩, ⟨(3585122548071/5000000000000 : ℚ),(7170245096143/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1346646356093/10000000000000 : ℚ),(673323178047/5000000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-26566839796781/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (21693829586247/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-833626878897619/14010000000000000 : ℚ), (-82459983753279/1167500000000000 : ℚ), (-1278738096153309/1396250000000000 : ℚ)]
            pairSlope := ![(38195634733729/109453125000000 : ℚ), (5464206583813/14593750000000 : ℚ), (2521661235198/1363525390625 : ℚ)]
            pairLower := ![(149/688 : ℚ), (41/160 : ℚ), (17/24 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (29/79 : ℚ), (1823/2048 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19534441027/250000000000 : ℚ),(781377641081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(502171981163/2500000000000 : ℚ),(2008687924653/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40184091139/2500000000000 : ℚ),(160736364557/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(668161500331/10000000000000 : ℚ),(167040375083/2500000000000 : ℚ)⟩, ⟨(7303535324831/10000000000000 : ℚ),(228235478901/312500000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-2086971107989/16000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (42153396657053/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-942560857797751/16345000000000000 : ℚ), (-160176568533883/2335000000000000 : ℚ), (-10413952231327907/11170000000000000 : ℚ)]
            pairSlope := ![(17112521482023/51078125000000 : ℚ), (5253624884859/14593750000000 : ℚ), (2032327730979/1090820312500 : ℚ)]
            pairLower := ![(149/688 : ℚ), (41/160 : ℚ), (17/24 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (29/79 : ℚ), (1823/2048 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18633670607/250000000000 : ℚ),(745346824281/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1916063484411/10000000000000 : ℚ),(479015871103/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(148899772081/10000000000000 : ℚ),(74449886041/5000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(635506494541/10000000000000 : ℚ),(317753247271/5000000000000 : ℚ)⟩, ⟨(7261159388133/10000000000000 : ℚ),(3630579694067/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-8265671971221/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (143264096012889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12256793576903/105000000000000 : ℚ), (-1415253449021423/10830000000000000 : ℚ), (-248812410589957/251500000000000 : ℚ)]
            pairSlope := ![(849797616739/1640625000000 : ℚ), (46158052383347/84609375000000 : ℚ), (2378024087019/1228027343750 : ℚ)]
            pairLower := ![(827/2752 : ℚ), (43/128 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (35/79 : ℚ), (925/1024 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607769997883/5000000000000 : ℚ),(1215539995767/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2653038815053/10000000000000 : ℚ),(1326519407527/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(77847399883/2000000000000 : ℚ),(48654624927/1250000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(4428587321027/10000000000000 : ℚ),(1107146830257/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(555086388049/5000000000000 : ℚ),(1110172776099/10000000000000 : ℚ)⟩, ⟨(7599286103719/10000000000000 : ℚ),(189982152593/250000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-16366227033937/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (56132911299883/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-457836812969/4000000000000 : ℚ), (-277977068498719/2166000000000000 : ℚ), (-2536334265293109/2515000000000000 : ℚ)]
            pairSlope := ![(157141849101/312500000000 : ℚ), (2804064477503/5288085937500 : ℚ), (9595379280369/4912109375000 : ℚ)]
            pairLower := ![(827/2752 : ℚ), (43/128 : ℚ), (71/96 : ℚ)]
            pairUpper := ![(29/64 : ℚ), (35/79 : ℚ), (925/1024 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(292254054177/2500000000000 : ℚ),(1169016216709/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159468498011/625000000000 : ℚ),(2551495968177/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(366527842071/10000000000000 : ℚ),(45815980259/1250000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(872458069349/2000000000000 : ℚ),(2181145173373/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(532945286127/5000000000000 : ℚ),(213178114451/2000000000000 : ℚ)⟩, ⟨(1890187526717/2500000000000 : ℚ),(7560750106869/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-35250967958289/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (25922349140643/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-123698272694669/1350000000000000 : ℚ), (-82459983753279/1167500000000000 : ℚ), (-1204726899469/875000000000 : ℚ)]
            pairSlope := ![(181185849723439/400781250000000 : ℚ), (5464206583813/14593750000000 : ℚ), (2079726899469/875000000000 : ℚ)]
            pairLower := ![(361/1376 : ℚ), (41/160 : ℚ), (41/48 : ℚ)]
            pairUpper := ![(19/44 : ℚ), (29/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(518396587621/5000000000000 : ℚ),(1036793175243/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1200108756511/5000000000000 : ℚ),(2400217513023/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(134886870251/5000000000000 : ℚ),(269773740503/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(1633447125221/2500000000000 : ℚ),(1306757700177/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(668161500331/10000000000000 : ℚ),(167040375083/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-13918493851231/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (50634363788767/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-30200437183867/337500000000000 : ℚ), (-160176568533883/2335000000000000 : ℚ), (-617751442997/437500000000 : ℚ)]
            pairSlope := ![(175241244350843/400781250000000 : ℚ), (5253624884859/14593750000000 : ℚ), (1055251442997/437500000000 : ℚ)]
            pairLower := ![(361/1376 : ℚ), (41/160 : ℚ), (41/48 : ℚ)]
            pairUpper := ![(19/44 : ℚ), (29/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(994178132229/10000000000000 : ℚ),(99417813223/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1150780995199/5000000000000 : ℚ),(2301561990399/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(252315605461/10000000000000 : ℚ),(126157802731/5000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(6482495190009/10000000000000 : ℚ),(648249519001/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(635506494541/10000000000000 : ℚ),(317753247271/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-51274913085653/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (6563967586389/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-690056363250419/4365000000000000 : ℚ), (-1415253449021423/10830000000000000 : ℚ), (-68864388559/48828125000 : ℚ)]
            pairSlope := ![(42556235430691/68203125000000 : ℚ), (46158052383347/84609375000000 : ℚ), (117692513559/48828125000 : ℚ)]
            pairLower := ![(1879/5504 : ℚ), (43/128 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (35/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377021419747/2500000000000 : ℚ),(1508085678989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3038873882587/10000000000000 : ℚ),(759718470647/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17164081967/312500000000 : ℚ),(109850124589/2000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(555086388049/5000000000000 : ℚ),(1110172776099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-20386361379493/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (64553682878751/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-226782305553001/1455000000000000 : ℚ), (-277977068498719/2166000000000000 : ℚ), (-2826115345777/1953125000000 : ℚ)]
            pairSlope := ![(13845917174819/22734375000000 : ℚ), (2804064477503/5288085937500 : ℚ), (4779240345777/1953125000000 : ℚ)]
            pairLower := ![(1879/5504 : ℚ), (43/128 : ℚ), (167/192 : ℚ)]
            pairUpper := ![(1/2 : ℚ), (35/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(728084334981/5000000000000 : ℚ),(1456168669963/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(293425831267/1000000000000 : ℚ),(2934258312671/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(260257336127/5000000000000 : ℚ),(104102934451/2000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(532945286127/5000000000000 : ℚ),(213178114451/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,1/8,0] : Fin 4 → ℝ) i) ((![7/8,1,5/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![3/4,1/2,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1,5/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,1/2,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1,5/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart053
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,1/2,1/8,1/2] : Fin 4 → ℝ) i) ((![1/2,3/4,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,1/8,0] : Fin 4 → ℝ) i) ((![7/8,1,5/16,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfFarEta12CoverPart031.checkedPacket, HlawkaHalfFarEta12CoverPart053.checkedPacket⟩

#print axioms solution
