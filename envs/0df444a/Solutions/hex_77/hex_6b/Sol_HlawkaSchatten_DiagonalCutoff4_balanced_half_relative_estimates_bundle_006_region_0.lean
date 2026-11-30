-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates_bundle_006_region_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:38:29.916231+00:00
-- url     : https://prove2.me/submissions/6e5eb924-f823-4860-9b8e-2ceb4131d674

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
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational

namespace HlawkaDualHalfClosedTree

def CoveredRange (p₀ p₁ e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc p₀ p₁, ∀ u : Fin 4 → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem covered_closed_range {p₀ p₁ e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hp₀ : (27/10:ℝ)≤p₀) (hp₁ : p₀<p₁)
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c p₀ ((p₁-p₀)^2/50) lo hi)
    (hU : EndpointSupport e c p₁ ((p₁-p₀)^2/50) lo hi) : CoveredRange p₀ p₁ e c lo hi := by
  intro p hp u hu
  let t i := if lo i<hi i then (u i-lo i)/(hi i-lo i) else 0
  have ht (i : Fin 4) : t i ∈ Icc 0 1 := by
    by_cases hWidth : lo i<hi i
    · simpa only [t,if_pos hWidth] using
        (show (u i-lo i)/(hi i-lo i) ∈ Icc (0:ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr hWidth.le),
            (div_le_one (sub_pos.mpr hWidth)).2 (sub_le_sub_right (hu i).2 _)⟩)
    · simp [t,hWidth,Set.mem_Icc]
  have same : mixedCoordinate lo hi t=u := by
    funext i
    by_cases hWidth : lo i<hi i
    · simp only [mixedCoordinate,t,if_pos hWidth]
      field_simp [ne_of_gt (sub_pos.mpr hWidth)]
      <;> ring
    · have eq : u i=lo i := ((hu i).2.trans (le_of_not_gt hWidth)).antisymm (hu i).1
      simp [mixedCoordinate,t,hWidth,eq]
  have gate := supported_cube hp₀ hp₁ hp hc ht h hL hU
  rwa [same] at gate

theorem covered_closed_box {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  exact covered_closed_range (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hc h
    (by norm_num; exact hL) (by norm_num; exact hU)

def check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper => decide (RationalCube e lo hi) &&
    decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
    check e c lo (Function.update hi axis midpoint) lower && check e c (Function.update lo axis midpoint) hi upper

theorem sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Icc 0 1) (h : check e c lo hi tree=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨norm,checkLow,checkHigh⟩ := h
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact covered_closed_box hc (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    exact covered_rational_split axis (ihL hL) (ihU hU)


end HlawkaDualHalfClosedTree
end

section
namespace HlawkaHalfEta19FacesSecondPart003
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (19/100 : ℚ)
private def reserve : ℚ := (37/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)]

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-13620457163369/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (196206116632389/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-101396435299057/2830000000000000 : ℚ), (-1512127468694649/3935000000000000 : ℚ), (-96531094243774817/108490000000000000 : ℚ)]
          pairSlope := ![(111710823447713/353750000000000 : ℚ), (132097507853247/122968750000000 : ℚ), (185123806432751753/101709375000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (2615/5184 : ℚ), (300/433 : ℚ)]
          pairUpper := ![(201/476 : ℚ), (21/32 : ℚ), (1695/1904 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250376050797/1250000000000 : ℚ),(2003008406377/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3633446604303/10000000000000 : ℚ),(227090412769/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(78803969683/500000000000 : ℚ),(1576079393661/10000000000000 : ℚ)⟩, ⟨(1856436385823/5000000000000 : ℚ),(3712872771647/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(487596508379/5000000000000 : ℚ),(975193016759/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1461125242057/2000000000000 : ℚ),(3652813105143/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-27219428790481/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (77590698695631/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-97947226250553/2830000000000000 : ℚ), (-605968092926631/1574000000000000 : ℚ), (-98221216420038981/108490000000000000 : ℚ)]
          pairSlope := ![(13405384167637/44218750000000 : ℚ), (130978164228471/122968750000000 : ℚ), (186419823555661633/101709375000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (2615/5184 : ℚ), (300/433 : ℚ)]
          pairUpper := ![(201/476 : ℚ), (21/32 : ℚ), (1695/1904 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(486061228401/2500000000000 : ℚ),(388848982721/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352684994071/1000000000000 : ℚ),(3526849940711/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1523064957129/10000000000000 : ℚ),(152306495713/1000000000000 : ℚ)⟩, ⟨(364537101001/1000000000000 : ℚ),(3645371010011/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(233512453301/2500000000000 : ℚ),(186809962641/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(7263276643089/10000000000000 : ℚ),(726327664309/1000000000000 : ℚ)⟩] }
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-9363853767417/40000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (154970297296983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-216458068065629/8642500000000000 : ℚ), (-6016807237864927/23050000000000000 : ℚ), (-137363934617035403/172163750000000000 : ℚ)]
            pairSlope := ![(49591408636077/216062500000000 : ℚ), (18876311541873/22509765625000 : ℚ), (58635479460651561/34432750000000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (1157/2592 : ℚ), (257/390 : ℚ)]
            pairUpper := ![(5533/16608 : ℚ), (11561/20736 : ℚ), (2989/3464 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86064832421/625000000000 : ℚ),(1377037318737/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1434910160157/5000000000000 : ℚ),(573964064063/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(3242985404107/10000000000000 : ℚ),(810746351027/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(257102918323/5000000000000 : ℚ),(514205836647/10000000000000 : ℚ)⟩, ⟨(516261970321/2500000000000 : ℚ),(413009576257/2000000000000 : ℚ)⟩, ⟨(671521134481/1000000000000 : ℚ),(6715211344811/10000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-18583533546841/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (60859998508881/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-828662091741631/34570000000000000 : ℚ), (-187007246500951/720312500000000 : ℚ), (-101450831292950567/125210000000000000 : ℚ)]
            pairSlope := ![(235553988829407/1080312500000000 : ℚ), (18579226485933/22509765625000 : ℚ), (2678750909229291/1565125000000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (1157/2592 : ℚ), (257/390 : ℚ)]
            pairUpper := ![(5533/16608 : ℚ), (11561/20736 : ℚ), (2989/3464 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41481101667/312500000000 : ℚ),(265479050669/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(553272713717/2000000000000 : ℚ),(1383181784293/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(397007245507/1250000000000 : ℚ),(3176057964057/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(486708766373/10000000000000 : ℚ),(243354383187/5000000000000 : ℚ)⟩, ⟨(2005596886451/10000000000000 : ℚ),(501399221613/2500000000000 : ℚ)⟩, ⟨(3332936899451/5000000000000 : ℚ),(6665873798903/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-63997176676017/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (188673971746527/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-441479557877219/6458000000000000 : ℚ), (-379608944606181/1088000000000000 : ℚ), (-109154793579553961/124165000000000000 : ℚ)]
            pairSlope := ![(391520577334521/1009062500000000 : ℚ), (42658221967083/42500000000000 : ℚ), (13994828598087597/7760312500000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (5243/10368 : ℚ), (217/312 : ℚ)]
            pairUpper := ![(3431/8304 : ℚ), (6331/10368 : ℚ), (1523/1732 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(941134951117/5000000000000 : ℚ),(376453980447/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13975849759/40000000000 : ℚ),(3493962439751/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(15866792667/100000000000 : ℚ),(1586679266701/10000000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(459758877423/5000000000000 : ℚ),(919517754847/10000000000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(7066598912997/10000000000000 : ℚ),(3533299456499/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-25549247701009/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (2981048813083/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-429180059497967/6458000000000000 : ℚ), (-2790866128723/8000000000000 : ℚ), (-44414477931353849/49666000000000000 : ℚ)]
            pairSlope := ![(37716083881707/100906250000000 : ℚ), (310347956493/312500000000 : ℚ), (11270866005093357/6208250000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (5243/10368 : ℚ), (217/312 : ℚ)]
            pairUpper := ![(3431/8304 : ℚ), (6331/10368 : ℚ), (1523/1732 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456236566089/2500000000000 : ℚ),(1824946264357/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(846888867353/2500000000000 : ℚ),(3387555469413/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(306699724543/2000000000000 : ℚ),(383374655679/2500000000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(219941304681/2500000000000 : ℚ),(35190608749/400000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(877663537653/1250000000000 : ℚ),(280852332049/400000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-95779087717759/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (243201562861671/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-326454839408719883/2756090000000000000 : ℚ), (-1512127468694649/3935000000000000 : ℚ), (-452305400400801/332500000000000 : ℚ)]
          pairSlope := ![(97271335107204573/172255625000000000 : ℚ), (132097507853247/122968750000000 : ℚ), (784805400400801/332500000000000 : ℚ)]
          pairLower := ![(1051/4152 : ℚ), (2615/5184 : ℚ), (733/866 : ℚ)]
          pairUpper := ![(1013/1904 : ℚ), (21/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2817031991697/10000000000000 : ℚ),(1408515995849/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2251866322793/5000000000000 : ℚ),(4503732645587/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(122462326719/5000000000000 : ℚ),(244924653439/10000000000000 : ℚ)⟩, ⟨(78803969683/500000000000 : ℚ),(1576079393661/10000000000000 : ℚ)⟩, ⟨(1275006558521/2000000000000 : ℚ),(3187516396303/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1819888386331/10000000000000 : ℚ),(454972096583/2500000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-38523946728621/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (96784595952033/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-32086429263795221/275609000000000000 : ℚ), (-605968092926631/1574000000000000 : ℚ), (-463764195898687/332500000000000 : ℚ)]
          pairSlope := ![(94784519525769003/172255625000000000 : ℚ), (130978164228471/122968750000000 : ℚ), (796264195898687/332500000000000 : ℚ)]
          pairLower := ![(1051/4152 : ℚ), (2615/5184 : ℚ), (733/866 : ℚ)]
          pairUpper := ![(1013/1904 : ℚ), (21/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1375855240307/5000000000000 : ℚ),(550342096123/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4399299816001/10000000000000 : ℚ),(2199649908001/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(45733007919/2000000000000 : ℚ),(57166259899/2500000000000 : ℚ)⟩, ⟨(1523064957129/10000000000000 : ℚ),(152306495713/1000000000000 : ℚ)⟩, ⟨(6322105330721/10000000000000 : ℚ),(3161052665361/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(881681814059/5000000000000 : ℚ),(1763363628119/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-72759233459487/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (204550031693223/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5266733973793093/57087000000000000 : ℚ), (-388114178835461/1310000000000000 : ℚ), (-904887415839309683/744230000000000000 : ℚ)]
            pairSlope := ![(8377981324636007/17839687500000000 : ℚ), (61036916160177/66523437500000 : ℚ), (40812650462940993/18605750000000000 : ℚ)]
            pairLower := ![(547/2248 : ℚ), (1157/2592 : ℚ), (647/780 : ℚ)]
            pairUpper := ![(1283/2768 : ℚ), (6331/10368 : ℚ), (3255/3464 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2139977454689/10000000000000 : ℚ),(213997745469/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1893981774937/5000000000000 : ℚ),(30303708399/80000000000 : ℚ)⟩]
            lowerPowers := ![⟨(220148511037/10000000000000 : ℚ),(110074255519/5000000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(754564108133/1250000000000 : ℚ),(1207302573013/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1254190597471/10000000000000 : ℚ),(39193456171/312500000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(8453321680303/10000000000000 : ℚ),(528332605019/625000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-29116381689917/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (80989485950109/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2059525378545073/22834800000000000 : ℚ), (-24189145387727/81875000000000 : ℚ), (-925820429833317287/744230000000000000 : ℚ)]
            pairSlope := ![(8116416103895441/17839687500000000 : ℚ), (30122897686803/33261718750000 : ℚ), (4131757743580779/1860575000000000 : ℚ)]
            pairLower := ![(547/2248 : ℚ), (1157/2592 : ℚ), (647/780 : ℚ)]
            pairUpper := ![(1283/2768 : ℚ), (6331/10368 : ℚ), (3255/3464 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039870774639/5000000000000 : ℚ),(2079741549279/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3681340270459/10000000000000 : ℚ),(184067013523/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(51282042247/2500000000000 : ℚ),(205128168989/10000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(598035017381/1000000000000 : ℚ),(5980350173811/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(120688688833/1000000000000 : ℚ),(1206886888331/10000000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(421352966249/500000000000 : ℚ),(8427059324981/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-86394949006157/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (227913510817287/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-40842998984736187/290110000000000000 : ℚ), (-388114178835461/1310000000000000 : ℚ), (-50149457557949/33250000000000 : ℚ)]
            pairSlope := ![(183835153762294953/308241875000000000 : ℚ), (61036916160177/66523437500000 : ℚ), (83399457557949/33250000000000 : ℚ)]
            pairLower := ![(85/281 : ℚ), (1157/2592 : ℚ), (1427/1560 : ℚ)]
            pairUpper := ![(4267/8304 : ℚ), (6331/10368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(317628488993/1250000000000 : ℚ),(508205582389/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422062057069/1000000000000 : ℚ),(4220620570691/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(198104362811/5000000000000 : ℚ),(396208725623/10000000000000 : ℚ)⟩, ⟨(17701317943/156250000000 : ℚ),(1132884348353/10000000000000 : ℚ)⟩, ⟨(1965388092577/2500000000000 : ℚ),(7861552370309/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1656743656349/10000000000000 : ℚ),(33134873127/200000000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-6936639476387/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (90527525271667/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20106195684552109/145055000000000000 : ℚ), (-24189145387727/81875000000000 : ℚ), (-1839732149357/1187500000000 : ℚ)]
            pairSlope := ![(44819277032193903/77060468750000000 : ℚ), (30122897686803/33261718750000 : ℚ), (3027232149357/1187500000000 : ℚ)]
            pairLower := ![(85/281 : ℚ), (1157/2592 : ℚ), (1427/1560 : ℚ)]
            pairUpper := ![(4267/8304 : ℚ), (6331/10368 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(495474248313/2000000000000 : ℚ),(1238685620783/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1028721878087/2500000000000 : ℚ),(4114887512349/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(373215494721/10000000000000 : ℚ),(186607747361/5000000000000 : ℚ)⟩, ⟨(1088104220479/10000000000000 : ℚ),(3400325689/31250000000 : ℚ)⟩, ⟨(1565320511887/2000000000000 : ℚ),(1956650639859/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1602496469829/10000000000000 : ℚ),(160249646983/1000000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/2 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-35997164703587/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (131332513829193/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-53945235144259/2241250000000000 : ℚ), (-231076553006431/1217000000000000 : ℚ), (-357177764211436843/500270000000000000 : ℚ)]
          pairSlope := ![(62113829645381/280156250000000 : ℚ), (65531583064809/95078125000000 : ℚ), (49945258137228831/31266875000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (671/1728 : ℚ), (214/347 : ℚ)]
          pairUpper := ![(2917/8992 : ℚ), (5243/10368 : ℚ), (529/624 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1058740138339/10000000000000 : ℚ),(52937006917/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2432083589429/10000000000000 : ℚ),(243208358943/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(1355806183983/5000000000000 : ℚ),(2711612367967/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(478537915433/10000000000000 : ℚ),(239268957717/5000000000000 : ℚ)⟩, ⟨(15866792667/100000000000 : ℚ),(1586679266701/10000000000000 : ℚ)⟩, ⟨(6402239585673/10000000000000 : ℚ),(3201119792837/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-2843727340767/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (51326508491467/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-37510930685017/1630000000000000 : ℚ), (-571253155601073/3042500000000000 : ℚ), (-362031933039328059/500270000000000000 : ℚ)]
          pairSlope := ![(535813447863/2546875000000 : ℚ), (1002091229217/1485595703125 : ℚ), (50108934038161401/31266875000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (671/1728 : ℚ), (214/347 : ℚ)]
          pairUpper := ![(2917/8992 : ℚ), (5243/10368 : ℚ), (529/624 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203123381483/2000000000000 : ℚ),(126952113427/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72906972289/312500000000 : ℚ),(2333023113249/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(1323432590839/5000000000000 : ℚ),(2646865181679/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2827159933/62500000000 : ℚ),(452345589281/10000000000000 : ℚ)⟩, ⟨(306699724543/2000000000000 : ℚ),(383374655679/2500000000000 : ℚ)⟩, ⟨(253983479027/400000000000 : ℚ),(1587396743919/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-52111446484109/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (165779794335843/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-75881397493/1140625000000 : ℚ), (-313207191865099/1152500000000000 : ℚ), (-901849482619324199/1127270000000000000 : ℚ)]
          pairSlope := ![(270622866981/712890625000 : ℚ), (7742119959009/9003906250000 : ℚ), (48102513794402613/28181750000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (3137/6912 : ℚ), (913/1388 : ℚ)]
          pairUpper := ![(1823/4496 : ℚ), (2929/5184 : ℚ), (1351/1560 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191586200309/1250000000000 : ℚ),(1532689602473/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(767499047851/2500000000000 : ℚ),(613999238281/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1184838427041/10000000000000 : ℚ),(592419213521/5000000000000 : ℚ)⟩, ⟨(403394111009/1250000000000 : ℚ),(3227152888073/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(873962882623/10000000000000 : ℚ),(13655670041/156250000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(6781613376833/10000000000000 : ℚ),(3390806688417/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-20725168284699/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (65234349526379/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1085167765625203/16790000000000000 : ℚ), (-194838356808219/720312500000000 : ℚ), (-183180288801401707/225454000000000000 : ℚ)]
          pairSlope := ![(5991753658717/16396484375000 : ℚ), (76258493911233/90039062500000 : ℚ), (48350011699809339/28181750000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (3137/6912 : ℚ), (913/1388 : ℚ)]
          pairUpper := ![(1823/4496 : ℚ), (2929/5184 : ℚ), (1351/1560 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1480369163191/10000000000000 : ℚ),(185046145399/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185324856609/625000000000 : ℚ),(593039541149/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(569475015001/5000000000000 : ℚ),(1138950030003/10000000000000 : ℚ)⟩, ⟨(790066441081/2500000000000 : ℚ),(126410630573/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(417696668209/5000000000000 : ℚ),(835393336419/10000000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(6733014726107/10000000000000 : ℚ),(1683253681527/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-5380440793813/40000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (109329264972081/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10793774681247/464375000000000 : ℚ), (-76993189322551/582500000000000 : ℚ), (-3027249528255329/4930000000000000 : ℚ)]
          pairSlope := ![(6243131862979/29023437500000 : ℚ), (502680363129/910156250000 : ℚ), (18088860573971/12325000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (107/324 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(1227/3872 : ℚ), (3137/6912 : ℚ), (2301/2776 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(395620646603/5000000000000 : ℚ),(791241293207/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2024616018001/10000000000000 : ℚ),(1012308009001/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(449215650023/10000000000000 : ℚ),(56151956253/1250000000000 : ℚ)⟩, ⟨(1184838427041/10000000000000 : ℚ),(592419213521/5000000000000 : ℚ)⟩, ⟨(1506198921399/2500000000000 : ℚ),(6024795685597/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-10569033964549/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (1699901098071/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-32995130785521/1486000000000000 : ℚ), (-3328141527137529/25630000000000000 : ℚ), (-1530342257023349/2465000000000000 : ℚ)]
          pairSlope := ![(2959083726247/14511718750000 : ℚ), (26884970076339/50058593750000 : ℚ), (339488176746737/231093750000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (107/324 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(1227/3872 : ℚ), (3137/6912 : ℚ), (2301/2776 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(377465498733/5000000000000 : ℚ),(754930997467/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(965852896631/5000000000000 : ℚ),(1931705793263/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(106032828683/2500000000000 : ℚ),(424131314733/10000000000000 : ℚ)⟩, ⟨(569475015001/5000000000000 : ℚ),(1138950030003/10000000000000 : ℚ)⟩, ⟨(1193705451121/2000000000000 : ℚ),(2984263627803/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-41720774934779/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (144119082057003/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-205944338287469/3170000000000000 : ℚ), (-627402060966627/3042500000000000 : ℚ), (-2505172288438143/3554000000000000 : ℚ)]
          pairSlope := ![(7379846305359/19812500000000 : ℚ), (13793536628703/19015625000000 : ℚ), (440798008988659/277656250000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (521/1296 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(351/880 : ℚ), (1795/3456 : ℚ), (1179/1388 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1227081615727/10000000000000 : ℚ),(76692600983/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333608986243/1250000000000 : ℚ),(533774377989/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(170788389967/2000000000000 : ℚ),(213485487459/2500000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(209009491339/2500000000000 : ℚ),(836037965357/10000000000000 : ℚ)⟩, ⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(1609072912577/2500000000000 : ℚ),(6436291650309/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-16524516888457/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (11295558003763/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7998802141053/126800000000000 : ℚ), (-497075475860261/2434000000000000 : ℚ), (-6346867189574297/8885000000000000 : ℚ)]
          pairSlope := ![(1774925474201/4953125000000 : ℚ), (67597194622869/95078125000000 : ℚ), (442176258984741/277656250000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (521/1296 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(351/880 : ℚ), (1795/3456 : ℚ), (1179/1388 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147540329361/1250000000000 : ℚ),(1180322634889/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1283586136791/5000000000000 : ℚ),(2567172273583/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(81590573323/1000000000000 : ℚ),(815905733231/10000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(399242922679/5000000000000 : ℚ),(798485845359/10000000000000 : ℚ)⟩, ⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(6383986091773/10000000000000 : ℚ),(3191993045887/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-11812711917387/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (179380380673251/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-251247731312530957/2951830000000000000 : ℚ), (-253926346096621/1145000000000000 : ℚ), (-1570218731307978829/1349570000000000000 : ℚ)]
          pairSlope := ![(8256740966578247/18448937500000000 : ℚ), (2760091866063/3578125000000 : ℚ), (36030831020228811/16869625000000000 : ℚ)]
          pairLower := ![(1137/4840 : ℚ), (671/1728 : ℚ), (561/694 : ℚ)]
          pairUpper := ![(127/281 : ℚ), (2929/5184 : ℚ), (2911/3120 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1737163517261/10000000000000 : ℚ),(868581758631/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(830464725339/2500000000000 : ℚ),(3321858901357/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6256346591/312500000000 : ℚ),(200203090913/10000000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(2815134566931/5000000000000 : ℚ),(5630269133863/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11715558119/100000000000 : ℚ),(1171555811901/10000000000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(8292711387629/10000000000000 : ℚ),(829271138763/1000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-23544621416103/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (566000513551/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15329592512516727/184489375000000000 : ℚ), (-251920626865347/1145000000000000 : ℚ), (-1605279623017940489/1349570000000000000 : ℚ)]
          pairSlope := ![(499246750730101/1153058593750000 : ℚ), (13554237071421/17890625000000 : ℚ), (4556083345705437/2108703125000000 : ℚ)]
          pairLower := ![(1137/4840 : ℚ), (671/1728 : ℚ), (561/694 : ℚ)]
          pairUpper := ![(127/281 : ℚ), (2929/5184 : ℚ), (2911/3120 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1681758672577/10000000000000 : ℚ),(840879336289/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(803978002203/2500000000000 : ℚ),(3215912008813/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(186215802671/10000000000000 : ℚ),(11638487667/625000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(2785347138041/5000000000000 : ℚ),(5570694276083/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(225189350627/2000000000000 : ℚ),(70371672071/625000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(4132005926397/5000000000000 : ℚ),(1652802370559/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-71073757171589/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (8062145702973/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-28977292487530123/226927600000000000 : ℚ), (-253926346096621/1145000000000000 : ℚ), (-246888418953877/166250000000000 : ℚ)]
          pairSlope := ![(39878576597221659/70914875000000000 : ℚ), (2760091866063/3578125000000 : ℚ), (413138418953877/166250000000000 : ℚ)]
          pairLower := ![(1403/4840 : ℚ), (671/1728 : ℚ), (1255/1388 : ℚ)]
          pairUpper := ![(2241/4496 : ℚ), (2929/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522601155673/2500000000000 : ℚ),(2090404622693/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3732474862487/10000000000000 : ℚ),(466559357811/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8829035113/250000000000 : ℚ),(353161404521/10000000000000 : ℚ)⟩, ⟨(777647377011/10000000000000 : ℚ),(194411844253/2500000000000 : ℚ)⟩, ⟨(7618798738017/10000000000000 : ℚ),(3809399369009/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1526026220179/10000000000000 : ℚ),(76301311009/500000000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-5685911055249/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (79768466965099/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28480436337295007/226927600000000000 : ℚ), (-251920626865347/1145000000000000 : ℚ), (-253529125043399/166250000000000 : ℚ)]
          pairSlope := ![(19412119209344631/35457437500000000 : ℚ), (13554237071421/17890625000000 : ℚ), (419779125043399/166250000000000 : ℚ)]
          pairLower := ![(1403/4840 : ℚ), (671/1728 : ℚ), (1255/1388 : ℚ)]
          pairUpper := ![(2241/4496 : ℚ), (2929/5184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203068251973/1000000000000 : ℚ),(2030682519731/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226614962969/625000000000 : ℚ),(725167881501/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165979271901/5000000000000 : ℚ),(331958543803/10000000000000 : ℚ)⟩, ⟨(741722836667/10000000000000 : ℚ),(185430709167/2500000000000 : ℚ)⟩, ⟨(1516104754993/2000000000000 : ℚ),(3790261887483/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(184226790633/1250000000000 : ℚ),(294762865013/2000000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-39325034529277/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (138851491649031/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-26202544853908981/433870000000000000 : ℚ), (-76993189322551/582500000000000 : ℚ), (-2666503536161693/2465000000000000 : ℚ)]
            pairSlope := ![(234623051988831/677921875000000 : ℚ), (502680363129/910156250000 : ℚ), (314580765419429/154062500000000 : ℚ)]
            pairLower := ![(295/1296 : ℚ), (107/324 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(1417/3872 : ℚ), (3137/6912 : ℚ), (5077/5552 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36144333207/312500000000 : ℚ),(9252949301/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1285661959713/5000000000000 : ℚ),(2571323919427/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22982430317/1250000000000 : ℚ),(183859442537/10000000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(165658285789/2500000000000 : ℚ),(662633143157/10000000000000 : ℚ)⟩, ⟨(1184838427041/10000000000000 : ℚ),(592419213521/5000000000000 : ℚ)⟩, ⟨(7854631340043/10000000000000 : ℚ),(1963657835011/2500000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-15558578003273/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (10870790760621/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6347240317174237/108467500000000000 : ℚ), (-3328141527137529/25630000000000000 : ℚ), (-2722433285405431/2465000000000000 : ℚ)]
            pairSlope := ![(2251323200082627/6779218750000000 : ℚ), (26884970076339/50058593750000 : ℚ), (79453242173661/38515625000000 : ℚ)]
            pairLower := ![(295/1296 : ℚ), (107/324 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(1417/3872 : ℚ), (3137/6912 : ℚ), (5077/5552 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(138915875029/1250000000000 : ℚ),(1111327000233/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2470634263777/10000000000000 : ℚ),(1235317131889/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6829781047/400000000000 : ℚ),(5335766443/312500000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(630151362229/10000000000000 : ℚ),(63015136223/1000000000000 : ℚ)⟩, ⟨(569475015001/5000000000000 : ℚ),(1138950030003/10000000000000 : ℚ)⟩, ⟨(7819584757521/10000000000000 : ℚ),(3909792378761/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-55813070744459/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (173099700149283/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-44121222508232159/375410000000000000 : ℚ), (-627402060966627/3042500000000000 : ℚ), (-10150149580802397/8885000000000000 : ℚ)]
            pairSlope := ![(944943640146/1833056640625 : ℚ), (13793536628703/19015625000000 : ℚ), (293040020805277/138828125000000 : ℚ)]
            pairLower := ![(1609/5184 : ℚ), (521/1296 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(389/880 : ℚ), (1795/3456 : ℚ), (2567/2776 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1641560904247/10000000000000 : ℚ),(205195113031/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(801387500691/2500000000000 : ℚ),(641110000553/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4247230571/100000000000 : ℚ),(424723057101/10000000000000 : ℚ)⟩, ⟨(170788389967/2000000000000 : ℚ),(213485487459/2500000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(55173522647/500000000000 : ℚ),(1103470452941/10000000000000 : ℚ)⟩, ⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(8095008304053/10000000000000 : ℚ),(4047504152027/5000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-22225562346803/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (68201348035447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-43257214595475933/375410000000000000 : ℚ), (-497075475860261/2434000000000000 : ℚ), (-62239190954723767/53310000000000000 : ℚ)]
            pairSlope := ![(586943153774109/1173156250000000 : ℚ), (67597194622869/95078125000000 : ℚ), (889002631717513/416484375000000 : ℚ)]
            pairLower := ![(1609/5184 : ℚ), (521/1296 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(389/880 : ℚ), (1795/3456 : ℚ), (2567/2776 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1587540167627/10000000000000 : ℚ),(396885041907/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1550030637169/5000000000000 : ℚ),(3100061274339/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(400590264891/10000000000000 : ℚ),(100147566223/2500000000000 : ℚ)⟩, ⟨(81590573323/1000000000000 : ℚ),(815905733231/10000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(105933678989/1000000000000 : ℚ),(1059336789891/10000000000000 : ℚ)⟩, ⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(806338913149/1000000000000 : ℚ),(8063389131491/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (7/32 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-49314360958447/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (160120098199071/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13329197684090579/142280000000000000 : ℚ), (-76993189322551/582500000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(2000711465040321/4446250000000000 : ℚ), (502680363129/910156250000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(241/864 : ℚ), (107/324 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(1607/3872 : ℚ), (3137/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1450422381129/10000000000000 : ℚ),(145042238113/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482593501843/5000000000000 : ℚ),(2965187003687/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(318316323587/10000000000000 : ℚ),(79579080897/2500000000000 : ℚ)⟩, ⟨(502186082051/10000000000000 : ℚ),(125546520513/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(18614330543/200000000000 : ℚ),(930716527151/10000000000000 : ℚ)⟩, ⟨(1184838427041/10000000000000 : ℚ),(592419213521/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-19592716234613/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (62942920363609/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12710769968741/138945312500000 : ℚ), (-3328141527137529/25630000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(120889015481817/277890625000000 : ℚ), (26884970076339/50058593750000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(241/864 : ℚ), (107/324 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(1607/3872 : ℚ), (3137/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(699739865521/5000000000000 : ℚ),(1399479731043/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2861041834709/10000000000000 : ℚ),(286104183471/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(298630440763/10000000000000 : ℚ),(74657610191/2500000000000 : ℚ)⟩, ⟨(118780902091/2500000000000 : ℚ),(95024721673/2000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(890679491179/10000000000000 : ℚ),(44533974559/500000000000 : ℚ)⟩, ⟨(569475015001/5000000000000 : ℚ),(1138950030003/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-66681754089803/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (193619229948873/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1963910803274081/12263500000000000 : ℚ), (-627402060966627/3042500000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(47714503804011/76646875000000 : ℚ), (13793536628703/19015625000000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(1231/3456 : ℚ), (521/1296 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(427/880 : ℚ), (1795/3456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1961228061463/10000000000000 : ℚ),(245153507683/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3585541295349/10000000000000 : ℚ),(71710825907/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(153988280791/2500000000000 : ℚ),(123190624633/2000000000000 : ℚ)⟩, ⟨(170788389967/2000000000000 : ℚ),(213485487459/2500000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1419227597979/10000000000000 : ℚ),(70961379899/500000000000 : ℚ)⟩, ⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-26641262561309/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (76537818206751/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9680962794251209/61317500000000000 : ℚ), (-497075475860261/2434000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(116403456450303/191617187500000 : ℚ), (67597194622869/95078125000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(1231/3456 : ℚ), (521/1296 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(427/880 : ℚ), (1795/3456 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(951473662903/5000000000000 : ℚ),(1902947325807/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(347899173667/1000000000000 : ℚ),(3478991736671/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(584967688101/10000000000000 : ℚ),(292483844051/5000000000000 : ℚ)⟩, ⟨(81590573323/1000000000000 : ℚ),(815905733231/10000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1368829347699/10000000000000 : ℚ),(13688293477/100000000000 : ℚ)⟩, ⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (5/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-19702490230913/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (247548731752719/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-508158308554119/3590000000000000 : ℚ), (-2607418804725009/4795000000000000 : ℚ), (-17217069491906207/16779375000000000 : ℚ)]
            pairSlope := ![(26538590548407/44875000000000 : ℚ), (99111036938301/74921875000000 : ℚ), (149336971023623201/75507187500000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (6331/10368 : ℚ), (657/866 : ℚ)]
            pairUpper := ![(477/952 : ℚ), (45/64 : ℚ), (3447/3808 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(724356258489/2500000000000 : ℚ),(2897425033957/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2292117886599/5000000000000 : ℚ),(4584235773199/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(4743819864671/10000000000000 : ℚ),(148244370771/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(386918834987/2500000000000 : ℚ),(1547675339949/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(3821023707867/5000000000000 : ℚ),(1528409483147/2000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-7928800720447/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (98565944940683/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3126256511763/22437500000000 : ℚ), (-5256687986817093/9590000000000000 : ℚ), (-280986426080331769/268470000000000000 : ℚ)]
            pairSlope := ![(64673288361003/112187500000000 : ℚ), (98857370115531/74921875000000 : ℚ), (75366659586758771/37753593750000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (6331/10368 : ℚ), (657/866 : ℚ)]
            pairUpper := ![(477/952 : ℚ), (45/64 : ℚ), (3447/3808 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(566342908603/2000000000000 : ℚ),(353964317877/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70004222259/156250000000 : ℚ),(4480270224577/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(584844723791/1250000000000 : ℚ),(4678757790329/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1495112712923/10000000000000 : ℚ),(373778178231/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(3802042345137/5000000000000 : ℚ),(304163387611/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-122846763285753/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (284462440070769/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-805861696545549/3305000000000000 : ℚ), (-593685515291649/894500000000000 : ℚ), (-32695672180487031/29450000000000000 : ℚ)]
            pairSlope := ![(84323552036899/103281250000000 : ℚ), (52347289649661/34941406250000 : ℚ), (15274521932853603/7362500000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (13763/20736 : ℚ), (1371/1732 : ℚ)]
            pairUpper := ![(69/119 : ℚ), (3/4 : ℚ), (219/238 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1806570048319/5000000000000 : ℚ),(3613140096639/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5267822964273/10000000000000 : ℚ),(2633911482137/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3306495525633/10000000000000 : ℚ),(1653247762817/5000000000000 : ℚ)⟩, ⟨(5320124935433/10000000000000 : ℚ),(2660062467717/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2295703250957/10000000000000 : ℚ),(1147851625479/5000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(3994030071067/5000000000000 : ℚ),(1597612028427/2000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-49639285133869/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (4549110905207/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-800837983655429/3305000000000000 : ℚ), (-12012914698219707/17890000000000000 : ℚ), (-100191350098847123/88350000000000000 : ℚ)]
            pairSlope := ![(82953512272099/103281250000000 : ℚ), (52403810825799/34941406250000 : ℚ), (138947077516270037/66262500000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (13763/20736 : ℚ), (1371/1732 : ℚ)]
            pairUpper := ![(69/119 : ℚ), (3/4 : ℚ), (219/238 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1772831611923/5000000000000 : ℚ),(3545663223847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2584722105231/5000000000000 : ℚ),(5169444210463/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1619710322461/5000000000000 : ℚ),(3239420644923/10000000000000 : ℚ)⟩, ⟨(5258311495229/10000000000000 : ℚ),(525831149523/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2233988101597/10000000000000 : ℚ),(1116994050799/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(24859060173/31250000000 : ℚ),(7954899255361/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-84684137715091/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (225061355411163/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2076740890666053/15005000000000000 : ℚ), (-2319264274396457/5117500000000000 : ℚ), (-266770642799609089/276497500000000000 : ℚ)]
            pairSlope := ![(545173992039429/937812500000000 : ℚ), (47216512697931/39980468750000 : ℚ), (26356215546981177/13824875000000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (2929/5184 : ℚ), (571/780 : ℚ)]
            pairUpper := ![(8191/16608 : ℚ), (13763/20736 : ℚ), (3103/3464 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498141986559/2000000000000 : ℚ),(622677483199/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130243839937/312500000000 : ℚ),(833560575597/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(4307864802543/10000000000000 : ℚ),(269241550159/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(741520047037/5000000000000 : ℚ),(59321603763/400000000000 : ℚ)⟩, ⟨(3306495525633/10000000000000 : ℚ),(1653247762817/5000000000000 : ℚ)⟩, ⟨(1485868940777/2000000000000 : ℚ),(3714672351943/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-33983803781029/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (89361541159803/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-51080072701809/375125000000000 : ℚ), (-29126029025911/63968750000000 : ℚ), (-217451650591784379/221198000000000000 : ℚ)]
            pairSlope := ![(531131405298477/937812500000000 : ℚ), (93879625897287/79960937500000 : ℚ), (13287415688064297/6912437500000000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (2929/5184 : ℚ), (571/780 : ℚ)]
            pairUpper := ![(8191/16608 : ℚ), (13763/20736 : ℚ), (3103/3464 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1213707277893/5000000000000 : ℚ),(2427414555787/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(507736029317/1250000000000 : ℚ),(4061888234537/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(424120378463/1000000000000 : ℚ),(4241203784631/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(357885316683/2500000000000 : ℚ),(1431541266733/10000000000000 : ℚ)⟩, ⟨(1619710322461/5000000000000 : ℚ),(3239420644923/10000000000000 : ℚ)⟩, ⟨(3694287649177/5000000000000 : ℚ),(1477715059671/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-109144592449829/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (264050024461497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6653344280654251/27730000000000000 : ℚ), (-689348317189009/1198750000000000 : ℚ), (-204756003068913459/194066000000000000 : ℚ)]
            pairSlope := ![(699186669990363/866562500000000 : ℚ), (102645560519253/74921875000000 : ℚ), (48808046428421397/24258250000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (6473/10368 : ℚ), (1199/1560 : ℚ)]
            pairUpper := ![(595/1038 : ℚ), (929/1296 : ℚ), (395/433 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(802533768013/2500000000000 : ℚ),(3210135072053/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977963053561/2000000000000 : ℚ),(2444907633903/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩, ⟨(4913323717053/10000000000000 : ℚ),(2456661858527/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(139105073587/625000000000 : ℚ),(2225681177393/10000000000000 : ℚ)⟩, ⟨(814027204883/2000000000000 : ℚ),(127191750763/312500000000 : ℚ)⟩, ⟨(487724818049/625000000000 : ℚ),(1560719417757/2000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-8801220072153/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (105335964397499/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5601351239963/23500000000000 : ℚ), (-5564778604661397/9590000000000000 : ℚ), (-522399059018266887/485165000000000000 : ℚ)]
            pairSlope := ![(1456713093873/1835937500000 : ℚ), (1601376888807/1170654296875 : ℚ), (12322241258347293/6064562500000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (6473/10368 : ℚ), (1199/1560 : ℚ)]
            pairUpper := ![(595/1038 : ℚ), (929/1296 : ℚ), (395/433 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(314329288291/1000000000000 : ℚ),(3143292882911/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598499797713/1250000000000 : ℚ),(957599676341/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩, ⟨(969817694673/2000000000000 : ℚ),(2424544236683/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2164606377179/10000000000000 : ℚ),(108230318859/500000000000 : ℚ)⟩, ⟨(40029434909/100000000000 : ℚ),(4002943490901/10000000000000 : ℚ)⟩, ⟨(7767840473921/10000000000000 : ℚ),(3883920236961/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (5/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-126267067331599/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (57884745205539/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-934923772108564099/3610330000000000000 : ℚ), (-2607418804725009/4795000000000000 : ℚ), (-373831335335933/261250000000000 : ℚ)]
            pairSlope := ![(3832824910144629/4512912500000000 : ℚ), (99111036938301/74921875000000 : ℚ), (635081335335933/261250000000000 : ℚ)]
            pairLower := ![(3431/8304 : ℚ), (6331/10368 : ℚ), (1523/1732 : ℚ)]
            pairUpper := ![(2269/3808 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3713737274457/10000000000000 : ℚ),(1856868637229/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2679849315071/5000000000000 : ℚ),(5359698630143/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(459758877423/5000000000000 : ℚ),(919517754847/10000000000000 : ℚ)⟩, ⟨(1319984348993/5000000000000 : ℚ),(2639968697987/10000000000000 : ℚ)⟩, ⟨(7066598912997/10000000000000 : ℚ),(3533299456499/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2470992354571/10000000000000 : ℚ),(617748088643/2500000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-2041891888891/3200000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (115770148833207/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-930170936223493537/3610330000000000000 : ℚ), (-5256687986817093/9590000000000000 : ℚ), (-30690940222783/20900000000000 : ℚ)]
            pairSlope := ![(94375650721945719/112822812500000000 : ℚ), (98857370115531/74921875000000 : ℚ), (51590940222783/20900000000000 : ℚ)]
            pairLower := ![(3431/8304 : ℚ), (6331/10368 : ℚ), (1523/1732 : ℚ)]
            pairUpper := ![(2269/3808 : ℚ), (45/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29169884127/80000000000 : ℚ),(911558878969/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2631139746209/5000000000000 : ℚ),(5262279492419/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(219941304681/2500000000000 : ℚ),(35190608749/400000000000 : ℚ)⟩, ⟨(2575654723531/10000000000000 : ℚ),(643913680883/2500000000000 : ℚ)⟩, ⟨(877663537653/1250000000000 : ℚ),(280852332049/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2407843629403/10000000000000 : ℚ),(601960907351/2500000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-149616572300291/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (322055922717549/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1236489196358590931/3289990000000000000 : ℚ), (-593685515291649/894500000000000 : ℚ), (-330921871608681/225625000000000 : ℚ)]
            pairSlope := ![(6828895299075969/6425761718750000 : ℚ), (52347289649661/34941406250000 : ℚ), (556546871608681/225625000000000 : ℚ)]
            pairLower := ![(8191/16608 : ℚ), (13763/20736 : ℚ), (3103/3464 : ℚ)]
            pairUpper := ![(157/238 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(880097484119/2000000000000 : ℚ),(1100121855149/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5963998568843/10000000000000 : ℚ),(1490999642211/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(741520047037/5000000000000 : ℚ),(59321603763/400000000000 : ℚ)⟩, ⟨(3306495525633/10000000000000 : ℚ),(1653247762817/5000000000000 : ℚ)⟩, ⟨(1485868940777/2000000000000 : ℚ),(3714672351943/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1626077654469/5000000000000 : ℚ),(3252155308939/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-60677402653963/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (129228521038419/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1238371419334479259/3289990000000000000 : ℚ), (-12012914698219707/17890000000000000 : ℚ), (-135899379162457/90250000000000 : ℚ)]
            pairSlope := ![(54154018221255267/51406093750000000 : ℚ), (52403810825799/34941406250000 : ℚ), (226149379162457/90250000000000 : ℚ)]
            pairLower := ![(8191/16608 : ℚ), (13763/20736 : ℚ), (3103/3464 : ℚ)]
            pairUpper := ![(157/238 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4334100189567/10000000000000 : ℚ),(33860157731/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1468505920891/2500000000000 : ℚ),(1174804736713/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(357885316683/2500000000000 : ℚ),(1431541266733/10000000000000 : ℚ)⟩, ⟨(1619710322461/5000000000000 : ℚ),(3239420644923/10000000000000 : ℚ)⟩, ⟨(3694287649177/5000000000000 : ℚ),(1477715059671/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1592602585913/5000000000000 : ℚ),(3185205171827/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-110032351571293/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (265400267848893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19841789183360173/81516100000000000 : ℚ), (-2319264274396457/5117500000000000 : ℚ), (-3330321741067/2375000000000 : ℚ)]
            pairSlope := ![(103914484993325427/127368906250000000 : ℚ), (47216512697931/39980468750000 : ℚ), (5705321741067/2375000000000 : ℚ)]
            pairLower := ![(1823/4496 : ℚ), (2929/5184 : ℚ), (1351/1560 : ℚ)]
            pairUpper := ![(9635/16608 : ℚ), (13763/20736 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(202265352153/625000000000 : ℚ),(3236245634449/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4914819774979/10000000000000 : ℚ),(245740988749/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(873962882623/10000000000000 : ℚ),(13655670041/156250000000 : ℚ)⟩, ⟨(2140655705931/10000000000000 : ℚ),(535163926483/2500000000000 : ℚ)⟩, ⟨(6781613376833/10000000000000 : ℚ),(3390806688417/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2299020446009/10000000000000 : ℚ),(229902044601/1000000000000 : ℚ)⟩, ⟨(3306495525633/10000000000000 : ℚ),(1653247762817/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-44370692544889/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (21178098677109/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1971765939874623939/8151610000000000000 : ℚ), (-29126029025911/63968750000000 : ℚ), (-18790606420447/13062500000000 : ℚ)]
            pairSlope := ![(204449157453291153/254737812500000000 : ℚ), (93879625897287/79960937500000 : ℚ), (31853106420447/13062500000000 : ℚ)]
            pairLower := ![(1823/4496 : ℚ), (2929/5184 : ℚ), (1351/1560 : ℚ)]
            pairUpper := ![(9635/16608 : ℚ), (13763/20736 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198083448861/625000000000 : ℚ),(3169335181777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4813204244797/10000000000000 : ℚ),(2406602122399/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(417696668209/5000000000000 : ℚ),(835393336419/10000000000000 : ℚ)⟩, ⟨(416082583559/2000000000000 : ℚ),(520103229449/2500000000000 : ℚ)⟩, ⟨(6733014726107/10000000000000 : ℚ),(1683253681527/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(447455188589/2000000000000 : ℚ),(1118637971473/5000000000000 : ℚ)⟩, ⟨(1619710322461/5000000000000 : ℚ),(3239420644923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-26812619146067/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (300549879446121/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2678406090110447863/7461910000000000000 : ℚ), (-689348317189009/1198750000000000 : ℚ), (-65056261415719/45125000000000 : ℚ)]
            pairSlope := ![(48109713246134301/46636937500000000 : ℚ), (102645560519253/74921875000000 : ℚ), (110181261415719/45125000000000 : ℚ)]
            pairLower := ![(4375/8992 : ℚ), (6473/10368 : ℚ), (2759/3120 : ℚ)]
            pairUpper := ![(671/1038 : ℚ), (929/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3943032227361/10000000000000 : ℚ),(1971516113681/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5565738508261/10000000000000 : ℚ),(2782869254131/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1429646777431/10000000000000 : ℚ),(178705847179/1250000000000 : ℚ)⟩, ⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩, ⟨(3587419725439/5000000000000 : ℚ),(7174839450879/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1539529284363/5000000000000 : ℚ),(3079058568727/10000000000000 : ℚ)⟩, ⟨(814027204883/2000000000000 : ℚ),(127191750763/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-54259244048167/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (120354090556271/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-536028330308363451/1492382000000000000 : ℚ), (-5564778604661397/9590000000000000 : ℚ), (-16692843751591/11281250000000 : ℚ)]
            pairSlope := ![(47647166488920573/46636937500000000 : ℚ), (1601376888807/1170654296875 : ℚ), (27974093751591/11281250000000 : ℚ)]
            pairLower := ![(4375/8992 : ℚ), (6473/10368 : ℚ), (2759/3120 : ℚ)]
            pairUpper := ![(671/1038 : ℚ), (929/1296 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3875660289153/10000000000000 : ℚ),(1937830144577/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(547064047983/1000000000000 : ℚ),(5470640479831/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1379065321319/10000000000000 : ℚ),(34476633033/250000000000 : ℚ)⟩, ⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩, ⟨(7130862179323/10000000000000 : ℚ),(1782715544831/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1506309491427/5000000000000 : ℚ),(602523796571/2000000000000 : ℚ)⟩, ⟨(40029434909/100000000000 : ℚ),(4002943490901/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-14429243605593/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (203463236547279/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-53116130313223/391250000000000 : ℚ), (-1013658209510433/2720000000000000 : ℚ), (-1790059599489850499/2007730000000000000 : ℚ)]
          pairSlope := ![(17510484568543/30566406250000 : ℚ), (22224619094553/21250000000000 : ℚ), (22832977887257343/12548312500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1795/3456 : ℚ), (485/694 : ℚ)]
          pairUpper := ![(4375/8992 : ℚ), (6473/10368 : ℚ), (2759/3120 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33155431079/156250000000 : ℚ),(2121947589057/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1883918856919/5000000000000 : ℚ),(3767837713839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(475053078717/1250000000000 : ℚ),(3800424629737/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1429646777431/10000000000000 : ℚ),(178705847179/1250000000000 : ℚ)⟩, ⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩, ⟨(3587419725439/5000000000000 : ℚ),(7174839450879/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-28866545325937/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (80546559193991/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-41788885678809/313000000000000 : ℚ), (-811799387947733/2176000000000000 : ℚ), (-1821392482936115913/2007730000000000000 : ℚ)]
          pairSlope := ![(27282251538687/48906250000000 : ℚ), (88064742864753/85000000000000 : ℚ), (9196810868818833/5019325000000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1795/3456 : ℚ), (485/694 : ℚ)]
          pairUpper := ![(4375/8992 : ℚ), (6473/10368 : ℚ), (2759/3120 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(515474023677/2500000000000 : ℚ),(2061896094709/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(366120723609/1000000000000 : ℚ),(3661207236091/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(1866470979409/5000000000000 : ℚ),(3732941958819/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1379065321319/10000000000000 : ℚ),(34476633033/250000000000 : ℚ)⟩, ⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩, ⟨(7130862179323/10000000000000 : ℚ),(1782715544831/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-96446739132707/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (244267597687851/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-686757089952109/2902000000000000 : ℚ), (-1264479220887203/2558750000000000 : ℚ), (-12436519929513639/12578000000000000 : ℚ)]
          pairSlope := ![(362191535326497/453437500000000 : ℚ), (99688404816801/79960937500000 : ℚ), (380397368957697/196531250000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (4043/6912 : ℚ), (1027/1388 : ℚ)]
          pairUpper := ![(319/562 : ℚ), (443/648 : ℚ), (176/195 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2836668798019/10000000000000 : ℚ),(141833439901/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(565434253907/1250000000000 : ℚ),(4523474031257/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(1108482006671/2500000000000 : ℚ),(886785605337/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(541859635963/2500000000000 : ℚ),(2167438543853/10000000000000 : ℚ)⟩, ⟨(28650191683/80000000000 : ℚ),(447659245047/1250000000000 : ℚ)⟩, ⟨(1895530431323/2500000000000 : ℚ),(7582121725293/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-7759495570181/16000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (97221341367139/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1705103604399279/7255000000000000 : ℚ), (-10179228308295027/20470000000000000 : ℚ), (-443706229994815497/440230000000000000 : ℚ)]
          pairSlope := ![(178029753312289/226718750000000 : ℚ), (3101925647727/2498779296875 : ℚ), (8595372095863527/4402300000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (4043/6912 : ℚ), (1027/1388 : ℚ)]
          pairUpper := ![(319/562 : ℚ), (443/648 : ℚ), (176/195 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4330075653/15625000000 : ℚ),(2771248417921/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1104787970081/2500000000000 : ℚ),(176766075213/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(873529716397/2000000000000 : ℚ),(2183824290993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2106927106693/10000000000000 : ℚ),(1053463553347/5000000000000 : ℚ)⟩, ⟨(351381571621/1000000000000 : ℚ),(3513815716211/10000000000000 : ℚ)⟩, ⟨(23572990269/31250000000 : ℚ),(7543356886081/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-60846175662213/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (36554072270661/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1087754031857061/8147500000000000 : ℚ), (-3476983114481927/11525000000000000 : ℚ), (-906992523691177/1130000000000000 : ℚ)]
          pairSlope := ![(57608872621179/101843750000000 : ℚ), (82622742700581/90039062500000 : ℚ), (1269373672797301/741562500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (307/648 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(9309/19360 : ℚ), (4043/6912 : ℚ), (2415/2776 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447398350457/2500000000000 : ℚ),(1789593401829/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3384636321357/10000000000000 : ℚ),(1692318160679/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1384821280781/10000000000000 : ℚ),(692410640391/5000000000000 : ℚ)⟩, ⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(686505020953/1000000000000 : ℚ),(6865050209531/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-24268588818401/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (72126824058553/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17109423628053/130360000000000 : ℚ), (-6934683662890083/23050000000000000 : ℚ), (-921200356504429/1130000000000000 : ℚ)]
          pairSlope := ![(28037855749431/50921875000000 : ℚ), (40768336392651/45019531250000 : ℚ), (638014660415351/370781250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (307/648 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(9309/19360 : ℚ), (4043/6912 : ℚ), (2415/2776 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(433367657471/2500000000000 : ℚ),(346694125977/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3278492002661/10000000000000 : ℚ),(1639246001331/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1335037954493/10000000000000 : ℚ),(667518977247/5000000000000 : ℚ)⟩, ⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(3408698628893/5000000000000 : ℚ),(6817397257787/10000000000000 : ℚ)⟩] }
      )
      (.split 0 (15/16 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-87563381584571/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (229849434175581/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1012553285584267/4330000000000000 : ℚ), (-1113611380808853/2525000000000000 : ℚ), (-178285019188325333/189477500000000000 : ℚ)]
            pairSlope := ![(21429909028143/27062500000000 : ℚ), (5717746729233/4931640625000 : ℚ), (355780432516876731/189477500000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (23441/41472 : ℚ), (941/1302 : ℚ)]
            pairUpper := ![(681/1210 : ℚ), (281/432 : ℚ), (309/347 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(515078715203/2000000000000 : ℚ),(160962098501/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4256471003251/10000000000000 : ℚ),(1064117750813/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2142876383543/10000000000000 : ℚ),(267859547943/1250000000000 : ℚ)⟩, ⟨(4161427433209/10000000000000 : ℚ),(416142743321/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(529561874749/2500000000000 : ℚ),(2118247498997/10000000000000 : ℚ)⟩, ⟨(626225780929/2000000000000 : ℚ),(1565564452323/5000000000000 : ℚ)⟩, ⟨(1462272485171/2000000000000 : ℚ),(7140002369/9765625000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-35161009878803/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (91319191213921/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3518713333549877/15155000000000000 : ℚ), (-313096661703619/707000000000000 : ℚ), (-363149015573946081/378955000000000000 : ℚ)]
            pairSlope := ![(73714577657963/94718750000000 : ℚ), (3976720118181/3452148437500 : ℚ), (717149769252939687/378955000000000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (23441/41472 : ℚ), (941/1302 : ℚ)]
            pairUpper := ![(681/1210 : ℚ), (281/432 : ℚ), (309/347 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2511500705627/10000000000000 : ℚ),(627875176407/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(830174465581/2000000000000 : ℚ),(2075436163953/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2082611088081/10000000000000 : ℚ),(1041305544041/5000000000000 : ℚ)⟩, ⟨(127950291447/312500000000 : ℚ),(818881865261/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2058234195961/10000000000000 : ℚ),(1029117097981/5000000000000 : ℚ)⟩, ⟨(3064517290101/10000000000000 : ℚ),(1532258645051/5000000000000 : ℚ)⟩, ⟨(2326107283/3200000000 : ℚ),(454317828711/625000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-81938413635949/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (44087764778001/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2879960668705953/12382000000000000 : ℚ), (-464972557581959/1145000000000000 : ℚ), (-6734214754985061/7505000000000000 : ℚ)]
            pairSlope := ![(1526046242362117/1934687500000000 : ℚ), (7881414316839/7156250000000 : ℚ), (214084841018097/117265625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(1405/2506 : ℚ), (1643/2592 : ℚ), (575/651 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301244167779/1250000000000 : ℚ),(2409953342233/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4082200442407/10000000000000 : ℚ),(510275055301/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(524103674001/2500000000000 : ℚ),(419282939201/2000000000000 : ℚ)⟩, ⟨(2920161889987/10000000000000 : ℚ),(730040472497/2500000000000 : ℚ)⟩, ⟨(7152115372077/10000000000000 : ℚ),(3576057686039/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-32861878504039/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (87472738211067/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14295691615720331/61910000000000000 : ℚ), (-932367483956427/2290000000000000 : ℚ), (-13705536333614139/15010000000000000 : ℚ)]
            pairSlope := ![(1499612626644979/1934687500000000 : ℚ), (19547639054577/17890625000000 : ℚ), (1077972587453979/586328125000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(1405/2506 : ℚ), (1643/2592 : ℚ), (575/651 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2347277036001/10000000000000 : ℚ),(1173638518001/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(497004194381/1250000000000 : ℚ),(3976033555049/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1018314581749/5000000000000 : ℚ),(2036629163499/10000000000000 : ℚ)⟩, ⟨(713587223923/2500000000000 : ℚ),(2854348895693/10000000000000 : ℚ)⟩, ⟨(177696495581/250000000000 : ℚ),(7107859823241/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (7/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-95178685269569/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (242240551361307/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-63867061241349811/276910000000000000 : ℚ), (-1013658209510433/2720000000000000 : ℚ), (-714106797342777/522500000000000 : ℚ)]
          pairSlope := ![(4090579803164767/5192062500000000 : ℚ), (22224619094553/21250000000000 : ℚ), (1236606797342777/522500000000000 : ℚ)]
          pairLower := ![(351/880 : ℚ), (1795/3456 : ℚ), (1179/1388 : ℚ)]
          pairUpper := ![(5097/8992 : ℚ), (6473/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1399686548081/5000000000000 : ℚ),(2799373096163/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7009275213/15625000000 : ℚ),(4485936136321/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(209009491339/2500000000000 : ℚ),(836037965357/10000000000000 : ℚ)⟩, ⟨(34107896563/200000000000 : ℚ),(1705394828151/10000000000000 : ℚ)⟩, ⟨(1609072912577/2500000000000 : ℚ),(6436291650309/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2159421919793/10000000000000 : ℚ),(1079710959897/5000000000000 : ℚ)⟩, ⟨(1401453441101/5000000000000 : ℚ),(2802906882203/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-38277997082861/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (96390925950429/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12680499079369767/55382000000000000 : ℚ), (-811799387947733/2176000000000000 : ℚ), (-366128413077211/261250000000000 : ℚ)]
          pairSlope := ![(1004964782422579/1298015625000000 : ℚ), (88064742864753/85000000000000 : ℚ), (627378413077211/261250000000000 : ℚ)]
          pairLower := ![(351/880 : ℚ), (1795/3456 : ℚ), (1179/1388 : ℚ)]
          pairUpper := ![(5097/8992 : ℚ), (6473/10368 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1367071324387/5000000000000 : ℚ),(109365705951/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4381405725019/10000000000000 : ℚ),(219070286251/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(399242922679/5000000000000 : ℚ),(798485845359/10000000000000 : ℚ)⟩, ⟨(1650439000179/10000000000000 : ℚ),(82521950009/500000000000 : ℚ)⟩, ⟨(6383986091773/10000000000000 : ℚ),(3191993045887/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1049495127417/5000000000000 : ℚ),(419798050967/2000000000000 : ℚ)⟩, ⟨(684414511973/2500000000000 : ℚ),(2737658047893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-119568938409277/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (55931917640103/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-965765112992136129/2799770000000000000 : ℚ), (-1264479220887203/2558750000000000 : ℚ), (-636577577292743/451250000000000 : ℚ)]
          pairSlope := ![(17592810152252467/17498562500000000 : ℚ), (99688404816801/79960937500000 : ℚ), (1087827577292743/451250000000000 : ℚ)]
          pairLower := ![(9309/19360 : ℚ), (4043/6912 : ℚ), (2415/2776 : ℚ)]
          pairUpper := ![(357/562 : ℚ), (443/648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27474480333/78125000000 : ℚ),(28133867861/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1294720315743/2500000000000 : ℚ),(5178881262973/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1384821280781/10000000000000 : ℚ),(692410640391/5000000000000 : ℚ)⟩, ⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(686505020953/1000000000000 : ℚ),(6865050209531/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1468541202091/5000000000000 : ℚ),(2937082404183/10000000000000 : ℚ)⟩, ⟨(28650191683/80000000000 : ℚ),(447659245047/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-48290607304573/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (111751615461607/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-482830838652684937/1399885000000000000 : ℚ), (-10179228308295027/20470000000000000 : ℚ), (-653113151547911/451250000000000 : ℚ)]
          pairSlope := ![(408053782230853/410122558593750 : ℚ), (3101925647727/2498779296875 : ℚ), (1104363151547911/451250000000000 : ℚ)]
          pairLower := ![(9309/19360 : ℚ), (4043/6912 : ℚ), (2415/2776 : ℚ)]
          pairUpper := ![(357/562 : ℚ), (443/648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1724664546591/5000000000000 : ℚ),(3449329093183/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2539809442309/5000000000000 : ℚ),(5079618884619/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1335037954493/10000000000000 : ℚ),(667518977247/5000000000000 : ℚ)⟩, ⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(3408698628893/5000000000000 : ℚ),(6817397257787/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2871195247677/10000000000000 : ℚ),(1435597623839/5000000000000 : ℚ)⟩, ⟨(351381571621/1000000000000 : ℚ),(3513815716211/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-76089859313753/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (210396597052851/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-97814038656431949/490040000000000000 : ℚ), (-3476983114481927/11525000000000000 : ℚ), (-1143725230315753/949200000000000 : ℚ)]
            pairSlope := ![(2181407621488623/3062750000000000 : ℚ), (82622742700581/90039062500000 : ℚ), (808572641452199/370781250000000 : ℚ)]
            pairLower := ![(1019/2592 : ℚ), (307/648 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(10031/19360 : ℚ), (4043/6912 : ℚ), (5191/5552 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1118968519319/5000000000000 : ℚ),(2237937038639/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(974058319689/2500000000000 : ℚ),(3896233278757/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100499943451/1250000000000 : ℚ),(803999547609/10000000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3388558321/20000000000 : ℚ),(1694279160501/10000000000000 : ℚ)⟩, ⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(833996528443/1000000000000 : ℚ),(8339965284431/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-30474461867497/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (83373450939889/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-193634077176714877/980080000000000000 : ℚ), (-6934683662890083/23050000000000000 : ℚ), (-365619396401113/296625000000000 : ℚ)]
            pairSlope := ![(4273980615714843/6125500000000000 : ℚ), (40768336392651/45019531250000 : ℚ), (818432565875329/370781250000000 : ℚ)]
            pairLower := ![(1019/2592 : ℚ), (307/648 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(10031/19360 : ℚ), (4043/6912 : ℚ), (5191/5552 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(272093409531/1250000000000 : ℚ),(2176747276249/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3789702315449/10000000000000 : ℚ),(75794046309/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30693241397/400000000000 : ℚ),(383665517463/5000000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1639482981811/10000000000000 : ℚ),(409870745453/2500000000000 : ℚ)⟩, ⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(1662395356439/2000000000000 : ℚ),(2077994195549/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-87469924440993/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (45938988545373/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-318584598879780973/1275170000000000000 : ℚ), (-3476983114481927/11525000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(651791055742299/796981250000000 : ℚ), (82622742700581/90039062500000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(749/1728 : ℚ), (307/648 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(10753/19360 : ℚ), (4043/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1286322418249/5000000000000 : ℚ),(2572644836499/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4253610050497/10000000000000 : ℚ),(2126805025249/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(209296907051/2000000000000 : ℚ),(130810566907/1250000000000 : ℚ)⟩, ⟨(1330519052753/10000000000000 : ℚ),(665259526377/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(102201105837/500000000000 : ℚ),(2044022116741/10000000000000 : ℚ)⟩, ⟨(1175276456627/5000000000000 : ℚ),(470110582651/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-35122787654707/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (91256007100401/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-316624340465172899/1275170000000000000 : ℚ), (-6934683662890083/23050000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(3205437261194223/3984906250000000 : ℚ), (40768336392651/45019531250000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(749/1728 : ℚ), (307/648 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(10753/19360 : ℚ), (4043/6912 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2508770546763/10000000000000 : ℚ),(627192636691/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(829600064549/2000000000000 : ℚ),(2074000161373/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1003644060417/10000000000000 : ℚ),(501822030209/5000000000000 : ℚ)⟩, ⟨(320434504631/2500000000000 : ℚ),(51269520741/400000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(992400123443/5000000000000 : ℚ),(1984800246887/10000000000000 : ℚ)⟩, ⟨(1144181804233/5000000000000 : ℚ),(2288363608467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-100472594275949/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (250638698072313/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1151047429294972987/3711130000000000000 : ℚ), (-71532819968001/170000000000000 : ℚ), (-52819742175927839/41610000000000000 : ℚ)]
            pairSlope := ![(10840368991526613/11597281250000000 : ℚ), (11987808919461/10625000000000 : ℚ), (365979905848123/162539062500000 : ℚ)]
            pairLower := ![(2467/5184 : ℚ), (707/1296 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(719/1210 : ℚ), (281/432 : ℚ), (328/347 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(369384537779/1250000000000 : ℚ),(2955076302233/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4641457371709/10000000000000 : ℚ),(464145737171/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(269334023267/2000000000000 : ℚ),(84166882271/625000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(613179338887/2500000000000 : ℚ),(2452717355549/10000000000000 : ℚ)⟩, ⟨(626225780929/2000000000000 : ℚ),(1565564452323/5000000000000 : ℚ)⟩, ⟨(268423056781/312500000000 : ℚ),(8589537816993/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-40447571509419/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (99832687756923/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-287119106945387547/927782500000000000 : ℚ), (-574158579008639/1360000000000000 : ℚ), (-27041664245732167/20805000000000000 : ℚ)]
            pairSlope := ![(1337983881724017/1449660156250000 : ℚ), (95214196165437/85000000000000 : ℚ), (92696608581481/40634765625000 : ℚ)]
            pairLower := ![(2467/5184 : ℚ), (707/1296 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(719/1210 : ℚ), (281/432 : ℚ), (328/347 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2889112250671/10000000000000 : ℚ),(180569515667/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(567231180437/1250000000000 : ℚ),(4537849443497/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1297586835243/10000000000000 : ℚ),(324396708811/2500000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2389707134579/10000000000000 : ℚ),(119485356729/500000000000 : ℚ)⟩, ⟨(3064517290101/10000000000000 : ℚ),(1532258645051/5000000000000 : ℚ)⟩, ⟨(8565387484401/10000000000000 : ℚ),(4282693742201/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-111928334674743/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (268270542036963/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-439113788616317781/1201355000000000000 : ℚ), (-71532819968001/170000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
            pairSlope := ![(24280031586591/23463964843750 : ℚ), (11987808919461/10625000000000 : ℚ), (187968964937/74218750000 : ℚ)]
            pairLower := ![(1765/3456 : ℚ), (707/1296 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(757/1210 : ℚ), (281/432 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3292009843373/10000000000000 : ℚ),(1646004921687/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1241993250171/2500000000000 : ℚ),(993594600137/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1629527278377/10000000000000 : ℚ),(814763639189/5000000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2818631978057/10000000000000 : ℚ),(1409315989029/5000000000000 : ℚ)⟩, ⟨(626225780929/2000000000000 : ℚ),(1565564452323/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-45149532284469/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (107069556228547/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-219723521131783273/600677500000000000 : ℚ), (-574158579008639/1360000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(3847266492990723/3754234375000000 : ℚ), (95214196165437/85000000000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(1765/3456 : ℚ), (707/1296 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(757/1210 : ℚ), (281/432 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1612483295873/5000000000000 : ℚ),(3224966591747/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1216699502597/2500000000000 : ℚ),(4866798010389/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(787843920561/5000000000000 : ℚ),(1575687841123/10000000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2753302317091/10000000000000 : ℚ),(688325579273/2500000000000 : ℚ)⟩, ⟨(3064517290101/10000000000000 : ℚ),(1532258645051/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,1/8,0] : Fin 4 → ℝ) i) ((![1,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 19/100
      let c : ℝ := 37/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![1/2,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(19/100:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(37/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfEta19FacesSecondPart003
end

open scoped BigOperators

theorem solution :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,1/8,0] : Fin 4 → ℝ) i) ((![1,0,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 19/100
      let c : ℝ := 37/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  exact HlawkaHalfEta19FacesSecondPart003.checkedPacket

#print axioms solution
