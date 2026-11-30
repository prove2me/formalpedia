-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_018
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:26:32.193889+00:00
-- url     : https://prove2.me/submissions/bc9514cd-c747-48e4-9481-4a53b4ef0263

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
namespace HlawkaHalfFarEta12CoverPart012
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ)) 3 (1/2 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (7/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 0 (13/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-353781493013/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-1430210220327/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-383115681399151/13554000000000000 : ℚ), (-743867020757/44125000000000 : ℚ), (-22393287765109/51875000000000 : ℚ)]
          pairSlope := ![(-168019799466343/529453125000000 : ℚ), (-12625204506091/55156250000000 : ℚ), (1608572966393/1296875000000 : ℚ)]
          pairLower := ![(-293/656 : ℚ), (-7/19 : ℚ), (69/160 : ℚ)]
          pairUpper := ![(-133/1408 : ℚ), (-5/64 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2601334507/2500000000000 : ℚ),(10405338029/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33106718063/2500000000000 : ℚ),(132426872253/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56737763537/500000000000 : ℚ),(1134755270741/10000000000000 : ℚ)⟩, ⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(1032211258827/10000000000000 : ℚ),(258052814707/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-128276834011/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-2565445577519/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-555141376083937/20331000000000000 : ℚ), (-2846851205089/176500000000000 : ℚ), (-360420540671289/830000000000000 : ℚ)]
          pairSlope := ![(-484703818774637/1588359375000000 : ℚ), (-12024167035001/55156250000000 : ℚ), (4810499130791/3890625000000 : ℚ)]
          pairLower := ![(-293/656 : ℚ), (-7/19 : ℚ), (69/160 : ℚ)]
          pairUpper := ![(-133/1408 : ℚ), (-5/64 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9162630999/10000000000000 : ℚ),(9162631/10000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58305581307/5000000000000 : ℚ),(23322232523/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1089934495097/10000000000000 : ℚ),(544967247549/5000000000000 : ℚ)⟩, ⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(4948516829/50000000000 : ℚ),(989703365801/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-47037124149/8000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-15233982237153/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-479619440206833/9662000000000000 : ℚ), (-72396231119023/2430000000000000 : ℚ), (-323864784658081/695000000000000 : ℚ)]
          pairSlope := ![(-36124644716853/94355468750000 : ℚ), (-826985817923/3037500000000 : ℚ), (13923636774087/10859375000000 : ℚ)]
          pairLower := ![(-79/168 : ℚ), (-61/160 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(-101/704 : ℚ), (-5/41 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4323265087/1250000000000 : ℚ),(34586120697/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282110782169/10000000000000 : ℚ),(28211078217/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(325985358613/2500000000000 : ℚ),(1303941434453/10000000000000 : ℚ)⟩, ⟨(740059437643/10000000000000 : ℚ),(185014859411/2500000000000 : ℚ)⟩, ⟨(1216717899977/10000000000000 : ℚ),(608358949989/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13217871887/2500000000000 : ℚ),(52871487549/10000000000000 : ℚ)⟩, ⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-435967381147/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-1117625931653/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2329710635225789/48310000000000000 : ℚ), (-487420869192049/17010000000000000 : ℚ), (-652232081168297/1390000000000000 : ℚ)]
          pairSlope := ![(-69743848174077/188710937500000 : ℚ), (-1106234046979/4252500000000 : ℚ), (13890097411377/10859375000000 : ℚ)]
          pairLower := ![(-79/168 : ℚ), (-61/160 : ℚ), (11/24 : ℚ)]
          pairUpper := ![(-101/704 : ℚ), (-5/41 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31140527223/10000000000000 : ℚ),(3892565903/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254005893557/10000000000000 : ℚ),(127002946779/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(313916385359/2500000000000 : ℚ),(1255665541437/10000000000000 : ℚ)⟩, ⟨(28208960669/400000000000 : ℚ),(352612008363/5000000000000 : ℚ)⟩, ⟨(292542506533/2500000000000 : ℚ),(1170170026133/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2998741173/625000000000 : ℚ),(47979858769/10000000000000 : ℚ)⟩, ⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (13/16 : ℚ)
      (.split 1 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-189177135321/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (4821639090093/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(10618729122509/5466000000000000 : ℚ), (721561071389/287000000000000 : ℚ), (-281013940315469/440000000000000 : ℚ)]
            pairSlope := ![(-23000692877323/213515625000000 : ℚ), (-5605862530721/179375000000000 : ℚ), (4141721874271/2750000000000 : ℚ)]
            pairLower := ![(-367/1312 : ℚ), (-13/79 : ℚ), (91/160 : ℚ)]
            pairUpper := ![(1/56 : ℚ), (1/16 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556403339/1000000000000 : ℚ),(5564033391/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89289612779/10000000000000 : ℚ),(4464480639/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40094705869/1250000000000 : ℚ),(320757646953/10000000000000 : ℚ)⟩, ⟨(15313832777/2000000000000 : ℚ),(38284581943/5000000000000 : ℚ)⟩, ⟨(2179153414617/10000000000000 : ℚ),(1089576707309/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-67802733457/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (1709830500081/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(48591956791/26689453125000 : ℚ), (6542718470049/2870000000000000 : ℚ), (-284332992190133/440000000000000 : ℚ)]
            pairSlope := ![(-21582944783113/213515625000000 : ℚ), (-2570675641131/89687500000000 : ℚ), (4148880802039/2750000000000 : ℚ)]
            pairLower := ![(-367/1312 : ℚ), (-13/79 : ℚ), (91/160 : ℚ)]
            pairUpper := ![(1/56 : ℚ), (1/16 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1210763097/2500000000000 : ℚ),(4843052389/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15543913637/2000000000000 : ℚ),(38859784093/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12038534499/400000000000 : ℚ),(75240840619/2500000000000 : ℚ)⟩, ⟨(34981604239/5000000000000 : ℚ),(69963208479/10000000000000 : ℚ)⟩, ⟨(2118526381713/10000000000000 : ℚ),(1059263190857/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-2979900643/40000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (973362152781/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-11179526391953/77345000000000000 : ℚ), (150247521933/170000000000000 : ℚ), (-30416861333053/70000000000000 : ℚ)]
              pairSlope := ![(-12299222361151/120851562500000 : ℚ), (-706931290133/10625000000000 : ℚ), (386873142571/328125000000 : ℚ)]
              pairLower := ![(-707/2720 : ℚ), (-4/19 : ℚ), (159/320 : ℚ)]
              pairUpper := ![(-1/704 : ℚ), (1/76 : ℚ), (93/128 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(438220681/10000000000000 : ℚ),(219110341/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18025225051/10000000000000 : ℚ),(4506306263/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(263085175197/10000000000000 : ℚ),(131542587599/5000000000000 : ℚ)⟩, ⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(756549412819/5000000000000 : ℚ),(1513098825639/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(40981/2000000000000 : ℚ),(102453/5000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(844242164727/2000000000000 : ℚ),(1055302705909/2500000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-5094616713/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (65860341899/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-5225768065199/38672500000000000 : ℚ), (4338327521/5312500000000 : ℚ), (-53472081701457/122500000000000 : ℚ)]
              pairSlope := ![(-45991783122417/483406250000000 : ℚ), (-653994466163/10625000000000 : ℚ), (2693228104927/2296875000000 : ℚ)]
              pairLower := ![(-707/2720 : ℚ), (-4/19 : ℚ), (159/320 : ℚ)]
              pairUpper := ![(-1/704 : ℚ), (1/76 : ℚ), (93/128 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45487649/1250000000000 : ℚ),(363901193/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7484129761/5000000000000 : ℚ),(14968259523/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(245945511921/10000000000000 : ℚ),(122972755961/5000000000000 : ℚ)⟩, ⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(292219805373/2000000000000 : ℚ),(730549513433/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(14763/1000000000000 : ℚ),(147631/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(259645445737/625000000000 : ℚ),(4154327131793/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-212391671267/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (5186154480741/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(32974064413497/10525000000000000 : ℚ), (150247521933/170000000000000 : ℚ), (-1287204724559119/1872500000000000 : ℚ)]
              pairSlope := ![(-9715979216383/164453125000000 : ℚ), (-706931290133/10625000000000 : ℚ), (1134423019281/731445312500 : ℚ)]
              pairLower := ![(-469/2176 : ℚ), (-4/19 : ℚ), (797/1280 : ℚ)]
              pairUpper := ![(17/352 : ℚ), (1/76 : ℚ), (157/192 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6246813859/10000000000000 : ℚ),(312340693/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96039897791/10000000000000 : ℚ),(1500623403/156250000000 : ℚ)⟩]
              lowerPowers := ![⟨(39666846741/2500000000000 : ℚ),(31733477393/2000000000000 : ℚ)⟩, ⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(2782726665819/10000000000000 : ℚ),(139136333291/500000000000 : ℚ)⟩]
              upperPowers := ![⟨(2796062637/10000000000000 : ℚ),(1398031319/5000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-76286369079/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (1843039800063/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(91134256384381/31575000000000000 : ℚ), (4338327521/5312500000000 : ℚ), (-2607167160618691/3745000000000000 : ℚ)]
              pairSlope := ![(-6757476798281/123339843750000 : ℚ), (-653994466163/10625000000000 : ℚ), (9096367242363/5851562500000 : ℚ)]
              pairLower := ![(-469/2176 : ℚ), (-4/19 : ℚ), (797/1280 : ℚ)]
              pairUpper := ![(17/352 : ℚ), (1/76 : ℚ), (157/192 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5449026361/10000000000000 : ℚ),(2724513181/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41887268183/5000000000000 : ℚ),(83774536367/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(146947894281/10000000000000 : ℚ),(73473947141/5000000000000 : ℚ)⟩, ⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(135879196991/500000000000 : ℚ),(2717583939821/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2402936029/10000000000000 : ℚ),(240293603/1000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩] }
          )
        )
      )
      (.split 1 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-10244437007/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (153770837049/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3119072886977/1240000000000000 : ℚ), (478889788199/355000000000000 : ℚ), (-662635626078119/1010000000000000 : ℚ)]
            pairSlope := ![(-10691700565917/77500000000000 : ℚ), (-4747764869601/88750000000000 : ℚ), (12046703983851/7890625000000 : ℚ)]
            pairLower := ![(-101/336 : ℚ), (-63/328 : ℚ), (223/384 : ℚ)]
            pairUpper := ![(-5/272 : ℚ), (1/41 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301306969/10000000000000 : ℚ),(30130697/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14238040467/10000000000000 : ℚ),(3559510117/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(97384910381/2500000000000 : ℚ),(15581585661/400000000000 : ℚ)⟩, ⟨(11624120557/1000000000000 : ℚ),(116241205571/10000000000000 : ℚ)⟩, ⟨(2305307294271/10000000000000 : ℚ),(36020426473/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(206007471/10000000000000 : ℚ),(12875467/625000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-3478685473/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (51663145809/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19113125677303/8060000000000000 : ℚ), (879425534663/710000000000000 : ℚ), (-26829416173703/40400000000000 : ℚ)]
            pairSlope := ![(-65446919949537/503750000000000 : ℚ), (-4373458893633/88750000000000 : ℚ), (12071699350941/7890625000000 : ℚ)]
            pairLower := ![(-101/336 : ℚ), (-63/328 : ℚ), (223/384 : ℚ)]
            pairUpper := ![(-5/272 : ℚ), (1/41 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62119383/2500000000000 : ℚ),(248477533/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11741624047/10000000000000 : ℚ),(733851503/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(183409053399/5000000000000 : ℚ),(366818106799/10000000000000 : ℚ)⟩, ⟨(107036879841/10000000000000 : ℚ),(53518439921/5000000000000 : ℚ)⟩, ⟨(448701480021/2000000000000 : ℚ),(1121753700053/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(42173829/2500000000000 : ℚ),(168695317/10000000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-976910909/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (-175074587109/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-46600209718813/9465000000000000 : ℚ), (-1702715584693/1652812500000000 : ℚ), (-1557582216676431/3310000000000000 : ℚ)]
              pairSlope := ![(-81032503407361/591562500000000 : ℚ), (-6774843074093/82640625000000 : ℚ), (7973712745239/6464843750000 : ℚ)]
              pairLower := ![(-395/1376 : ℚ), (-71/320 : ℚ), (25/48 : ℚ)]
              pairUpper := ![(-13/352 : ℚ), (-1/79 : ℚ), (377/512 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112237/39062500000 : ℚ),(28732673/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3242121983/10000000000000 : ℚ),(12664539/39062500000 : ℚ)⟩]
              lowerPowers := ![⟨(171993641261/5000000000000 : ℚ),(343987282523/10000000000000 : ℚ)⟩, ⟨(171590247269/10000000000000 : ℚ),(17159024727/1000000000000 : ℚ)⟩, ⟨(859125652649/5000000000000 : ℚ),(1718251305299/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(169391601/1250000000000 : ℚ),(1355132809/10000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(4376155553711/10000000000000 : ℚ),(273509722107/625000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-317600679/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (-11263136863/16000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-43915883872981/9465000000000000 : ℚ), (-25293911866063/26445000000000000 : ℚ), (-783387040083587/1655000000000000 : ℚ)]
              pairSlope := ![(-76159755982453/591562500000000 : ℚ), (-6283911677963/82640625000000 : ℚ), (7939741159533/6464843750000 : ℚ)]
              pairLower := ![(-395/1376 : ℚ), (-71/320 : ℚ), (25/48 : ℚ)]
              pairUpper := ![(-13/352 : ℚ), (-1/79 : ℚ), (377/512 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22685761/10000000000000 : ℚ),(11342881/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319975479/1250000000000 : ℚ),(2559803833/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(32317765083/1000000000000 : ℚ),(323177650831/10000000000000 : ℚ)⟩, ⟨(159146839579/10000000000000 : ℚ),(7957341979/500000000000 : ℚ)⟩, ⟨(332622494889/2000000000000 : ℚ),(831556237223/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(287271077/2500000000000 : ℚ),(1149084309/10000000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(1077423215239/2500000000000 : ℚ),(4309692860957/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-17844751549/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (1090432616427/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(13520290418021/25745000000000000 : ℚ), (-1702715584693/1652812500000000 : ℚ), (-339067890145521/470000000000000 : ℚ)]
              pairSlope := ![(-1159985739693/12570800781250 : ℚ), (-6774843074093/82640625000000 : ℚ), (2928648412393/1835937500000 : ℚ)]
              pairLower := ![(-1373/5504 : ℚ), (-71/320 : ℚ), (41/64 : ℚ)]
              pairUpper := ![(1/176 : ℚ), (-1/79 : ℚ), (211/256 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8200713/156250000000 : ℚ),(524845633/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100965983/50000000000 : ℚ),(20193196601/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(235439161521/10000000000000 : ℚ),(117719580761/5000000000000 : ℚ)⟩, ⟨(171590247269/10000000000000 : ℚ),(17159024727/1000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1730397/2000000000000 : ℚ),(4325993/5000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(1186710318593/2000000000000 : ℚ),(2966775796483/5000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-1224421497/16000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (370142607527/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(18914999591923/38617500000000000 : ℚ), (-25293911866063/26445000000000000 : ℚ), (-343668354199153/470000000000000 : ℚ)]
              pairSlope := ![(-6493162265359/75424804687500 : ℚ), (-6283911677963/82640625000000 : ℚ), (734434419793/458984375000 : ℚ)]
              pairLower := ![(-1373/5504 : ℚ), (-71/320 : ℚ), (41/64 : ℚ)]
              pairUpper := ![(1/176 : ℚ), (-1/79 : ℚ), (211/256 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(43729339/1000000000000 : ℚ),(437293391/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8412331989/5000000000000 : ℚ),(16824663979/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(219648533507/10000000000000 : ℚ),(54912133377/2500000000000 : ℚ)⟩, ⟨(159146839579/10000000000000 : ℚ),(7957341979/500000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(6680979/10000000000000 : ℚ),(334049/500000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(1469118596309/2500000000000 : ℚ),(5876474385237/10000000000000 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (13/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (13/16 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (-7/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-7/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-1711640743/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (249215028291/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-151127122419531/30370000000000000 : ℚ), (-16039080244223/1205000000000000 : ℚ), (-476544405627/406250000000 : ℚ)]
        pairSlope := ![(-178332089526913/949062500000000 : ℚ), (-34547325558261/188281250000000 : ℚ), (882794405627/406250000000 : ℚ)]
        pairLower := ![(-469/1312 : ℚ), (-25/79 : ℚ), (121/160 : ℚ)]
        pairUpper := ![(-3/112 : ℚ), (-5/64 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50342373/10000000000000 : ℚ),(25171187/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1153773279/2500000000000 : ℚ),(4615093117/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(621935462377/10000000000000 : ℚ),(310967731189/5000000000000 : ℚ)⟩, ⟨(447553416673/10000000000000 : ℚ),(223776708337/5000000000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(284648389/5000000000000 : ℚ),(569296779/10000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-562275809/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (81001080039/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-71883057599891/15185000000000000 : ℚ), (-30493924171637/2410000000000000 : ℚ), (-1462254956489/1218750000000 : ℚ)]
        pairSlope := ![(-169410294664163/949062500000000 : ℚ), (-16333787112231/94140625000000 : ℚ), (2681004956489/1218750000000 : ℚ)]
        pairLower := ![(-469/1312 : ℚ), (-25/79 : ℚ), (121/160 : ℚ)]
        pairUpper := ![(-3/112 : ℚ), (-5/64 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10040639/2500000000000 : ℚ),(40162557/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1840933637/5000000000000 : ℚ),(147274691/400000000000 : ℚ)⟩]
        lowerPowers := ![⟨(147688704101/2500000000000 : ℚ),(118150963281/2000000000000 : ℚ)⟩, ⟨(211266446301/5000000000000 : ℚ),(422532892603/10000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(95008811/2000000000000 : ℚ),(59380507/1250000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-130845219/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (49373645283/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(143004852953901/51430000000000000 : ℚ), (-1415770948319/44375000000000 : ℚ), (-388052913777/355468750000 : ℚ)]
        pairSlope := ![(-44532625649237/321437500000000 : ℚ), (-2992422020789/11093750000000 : ℚ), (743521663777/355468750000 : ℚ)]
        pairLower := ![(-881/2720 : ℚ), (-7/19 : ℚ), (229/320 : ℚ)]
        pairUpper := ![(7/352 : ℚ), (-41/304 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3848387/10000000000000 : ℚ),(962097/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228581691/2500000000000 : ℚ),(182865353/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(476539507693/10000000000000 : ℚ),(238269753847/5000000000000 : ℚ)⟩, ⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(4051826689783/10000000000000 : ℚ),(506478336223/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(254741391/10000000000000 : ℚ),(15921337/625000000000 : ℚ)⟩, ⟨(44746362579/10000000000000 : ℚ),(2237318129/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-40984143/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (3060292763/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(8438450520039/3214375000000000 : ℚ), (-5445696193159/177500000000000 : ℚ), (-3171646280203/2843750000000 : ℚ)]
        pairSlope := ![(-42094843565027/321437500000000 : ℚ), (-2285278212293/8875000000000 : ℚ), (6015396280203/2843750000000 : ℚ)]
        pairLower := ![(-881/2720 : ℚ), (-7/19 : ℚ), (229/320 : ℚ)]
        pairUpper := ![(7/352 : ℚ), (-41/304 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2927437/10000000000000 : ℚ),(1463719/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(347760541/5000000000000 : ℚ),(695521083/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(112605413761/2500000000000 : ℚ),(90084331009/2000000000000 : ℚ)⟩, ⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(996150929949/2500000000000 : ℚ),(3984603719797/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(104712201/5000000000000 : ℚ),(209424403/10000000000000 : ℚ)⟩, ⟨(5060148521/1250000000000 : ℚ),(40481188169/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (3/4 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 0 (25/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1278584678711/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (16058304169749/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(13068749395413/4270000000000000 : ℚ), (365443905829/170000000000000 : ℚ), (-241923151455107/220000000000000 : ℚ)]
          pairSlope := ![(-333554943627/8339843750000 : ℚ), (-5401859363/212500000000 : ℚ), (1418786624601/687500000000 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-3/20 : ℚ), (251/320 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (1/16 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1504217269/400000000000 : ℚ),(18802715863/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(297376003143/10000000000000 : ℚ),(37172000393/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(52219986547/5000000000000 : ℚ),(20887994619/2000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(5190558696351/10000000000000 : ℚ),(162204959261/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-474761887247/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (1179928875697/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(11923417875063/4270000000000000 : ℚ), (329750841407/170000000000000 : ℚ), (-123537210422643/110000000000000 : ℚ)]
          pairSlope := ![(-614903558571/16679687500000 : ℚ), (-24674302889/1062500000000 : ℚ), (716909192667/343750000000 : ℚ)]
          pairLower := ![(-319/1728 : ℚ), (-3/20 : ℚ), (251/320 : ℚ)]
          pairUpper := ![(1/16 : ℚ), (1/16 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33911563373/10000000000000 : ℚ),(16955781687/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(268165653567/10000000000000 : ℚ),(4190088337/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(11997454499/1250000000000 : ℚ),(95979635993/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(5127908812433/10000000000000 : ℚ),(2563954406217/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-2510605047851/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (24559071943563/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(651903513687867/181150000000000000 : ℚ), (365443905829/170000000000000 : ℚ), (-524272967399/359375000000 : ℚ)]
          pairSlope := ![(-7891507060857/707617187500000 : ℚ), (-5401859363/212500000000 : ℚ), (883647967399/359375000000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-3/20 : ℚ), (571/640 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (1/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14768264987/2000000000000 : ℚ),(9230165617/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56849703573/1250000000000 : ℚ),(90959525717/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25937067523/5000000000000 : ℚ),(51874135047/10000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(3674528048901/5000000000000 : ℚ),(7349056097803/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3004766413/1250000000000 : ℚ),(4807626261/2000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-943955629397/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (9136186087743/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(588192656428839/181150000000000000 : ℚ), (329750841407/170000000000000 : ℚ), (-1614618214601/1078125000000 : ℚ)]
          pairSlope := ![(-3623150123397/353808593750000 : ℚ), (-24674302889/1062500000000 : ℚ), (2692743214601/1078125000000 : ℚ)]
          pairLower := ![(-1477/10368 : ℚ), (-3/20 : ℚ), (571/640 : ℚ)]
          pairUpper := ![(3/28 : ℚ), (1/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33712701049/5000000000000 : ℚ),(67425402099/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(207640592903/5000000000000 : ℚ),(415281185807/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5882272731/1250000000000 : ℚ),(47058181849/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(3653628392699/5000000000000 : ℚ),(7307256785399/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5374509971/2500000000000 : ℚ),(4299607977/2000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-729598051473/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (11279583039843/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2560281721382681/1073490000000000000 : ℚ), (23351604963133/13295000000000000 : ℚ), (-3618624769153677/3275000000000000 : ℚ)]
          pairSlope := ![(-895922538333199/16773281250000000 : ℚ), (-59589622840779/1661875000000000 : ℚ), (26473889751367/12792968750000 : ℚ)]
          pairLower := ![(-527/2624 : ℚ), (-13/79 : ℚ), (3829/4864 : ℚ)]
          pairUpper := ![(223/5408 : ℚ), (7/162 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10729383109/5000000000000 : ℚ),(21458766219/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52220291851/2500000000000 : ℚ),(41776233481/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26225049333/2000000000000 : ℚ),(65562623333/5000000000000 : ℚ)⟩, ⟨(15313832777/2000000000000 : ℚ),(38284581943/5000000000000 : ℚ)⟩, ⟨(5241406708567/10000000000000 : ℚ),(655175838571/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(912418517/5000000000000 : ℚ),(364967407/2000000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-268113114259/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (4101164977239/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1175700761677199/536745000000000000 : ℚ), (8483248982799/5318000000000000 : ℚ), (-3695979184890763/3275000000000000 : ℚ)]
          pairSlope := ![(-165542318957509/3354656250000000 : ℚ), (-436371468773139/13295000000000000 : ℚ), (26756442217613/12792968750000 : ℚ)]
          pairLower := ![(-527/2624 : ℚ), (-13/79 : ℚ), (3829/4864 : ℚ)]
          pairUpper := ![(223/5408 : ℚ), (7/162 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19150936731/10000000000000 : ℚ),(4787734183/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93208294937/5000000000000 : ℚ),(1491332719/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15126507617/1250000000000 : ℚ),(121012060937/10000000000000 : ℚ)⟩, ⟨(34981604239/5000000000000 : ℚ),(69963208479/10000000000000 : ℚ)⟩, ⟨(5179077981247/10000000000000 : ℚ),(80923093457/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(1555920831/10000000000000 : ℚ),(24311263/156250000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-1572690408119/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (18294141587499/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(252019624110209/77362500000000000 : ℚ), (23351604963133/13295000000000000 : ℚ), (-29552836352707/20214843750000 : ℚ)]
          pairSlope := ![(-420307186194389/16923046875000000 : ℚ), (-59589622840779/1661875000000000 : ℚ), (49767680102707/20214843750000 : ℚ)]
          pairLower := ![(-847/5248 : ℚ), (-13/79 : ℚ), (8693/9728 : ℚ)]
          pairUpper := ![(14/169 : ℚ), (7/162 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46255600237/10000000000000 : ℚ),(23127800119/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42347549971/1250000000000 : ℚ),(338780399769/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1816527117/250000000000 : ℚ),(72661084681/10000000000000 : ℚ)⟩, ⟨(15313832777/2000000000000 : ℚ),(38284581943/5000000000000 : ℚ)⟩, ⟨(3690324207823/5000000000000 : ℚ),(7380648415647/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(12001943939/10000000000000 : ℚ),(600097197/500000000000 : ℚ)⟩, ⟨(2070494917/10000000000000 : ℚ),(1035247459/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-586211938603/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (6746884246729/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(456433124292539/154725000000000000 : ℚ), (8483248982799/5318000000000000 : ℚ), (-3792420075721/2526855468750 : ℚ)]
          pairSlope := ![(-27583055681363/1208789062500000 : ℚ), (-436371468773139/13295000000000000 : ℚ), (6319275544471/2526855468750 : ℚ)]
          pairLower := ![(-847/5248 : ℚ), (-13/79 : ℚ), (8693/9728 : ℚ)]
          pairUpper := ![(14/169 : ℚ), (7/162 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41872281327/10000000000000 : ℚ),(2617017583/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306676556669/10000000000000 : ℚ),(30667655667/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2653116663/400000000000 : ℚ),(2072747393/312500000000 : ℚ)⟩, ⟨(34981604239/5000000000000 : ℚ),(69963208479/10000000000000 : ℚ)⟩, ⟨(7339252402327/10000000000000 : ℚ),(917406550291/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(10596529717/10000000000000 : ℚ),(5298264859/5000000000000 : ℚ)⟩, ⟨(1769511217/10000000000000 : ℚ),(884755609/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.split 0 (25/32 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-1036749224799/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (2814480607473/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(103889293683073/29558000000000000 : ℚ), (20539637617059/24470000000000000 : ℚ), (-9779935717653433/9670000000000000 : ℚ)]
          pairSlope := ![(-9570529991451/577304687500000 : ℚ), (-96592476189719/1529375000000000 : ℚ), (14824861889917/7554687500000 : ℚ)]
          pairLower := ![(-1627/10816 : ℚ), (-121/592 : ℚ), (479/640 : ℚ)]
          pairUpper := ![(69/704 : ℚ), (1/76 : ℚ), (2207/2432 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30492624257/10000000000000 : ℚ),(15246312129/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260600056247/10000000000000 : ℚ),(32575007031/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(30042520421/5000000000000 : ℚ),(60085040843/10000000000000 : ℚ)⟩, ⟨(137483915337/10000000000000 : ℚ),(68741957669/5000000000000 : ℚ)⟩, ⟨(2286598745029/5000000000000 : ℚ),(4573197490059/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1889932813/1000000000000 : ℚ),(18899328131/10000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(769422104583/1000000000000 : ℚ),(7694221045831/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-383472171527/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (5150011523349/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(938490872885729/295580000000000000 : ℚ), (189493930471/244700000000000 : ℚ), (-4986670504401627/4835000000000000 : ℚ)]
          pairSlope := ![(-70322586699937/4618437500000000 : ℚ), (-44613913405393/764687500000000 : ℚ), (14960347806559/7554687500000 : ℚ)]
          pairLower := ![(-1627/10816 : ℚ), (-121/592 : ℚ), (479/640 : ℚ)]
          pairUpper := ![(69/704 : ℚ), (1/76 : ℚ), (2207/2432 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27390869393/10000000000000 : ℚ),(13695434697/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234091432879/10000000000000 : ℚ),(2926142911/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54655315349/10000000000000 : ℚ),(1093106307/200000000000 : ℚ)⟩, ⟨(126991623353/10000000000000 : ℚ),(63495811677/5000000000000 : ℚ)⟩, ⟨(4507416949203/10000000000000 : ℚ),(1126854237301/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(8413567653/5000000000000 : ℚ),(16827135307/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(7656963855847/10000000000000 : ℚ),(957120481981/1250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-583020611897/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (9794161775313/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(460482959639903/146185000000000000 : ℚ), (0 : ℚ), (-1444602618939167/1411250000000000 : ℚ)]
          pairSlope := ![(-357843680029/11420703125000 : ℚ), (-2829312087367/40000000000000 : ℚ), (174318619784553/88203125000000 : ℚ)]
          pairLower := ![(-931/5440 : ℚ), (-4/19 : ℚ), (917/1216 : ℚ)]
          pairUpper := ![(103/1408 : ℚ), (0 : ℚ), (349/384 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8573832527/5000000000000 : ℚ),(3429533011/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181373366209/10000000000000 : ℚ),(18137336621/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(85123036917/10000000000000 : ℚ),(42561518459/5000000000000 : ℚ)⟩, ⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(4667416465717/10000000000000 : ℚ),(2333708232859/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8578934237/10000000000000 : ℚ),(4289467119/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(3862818932723/5000000000000 : ℚ),(7725637865447/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-213360785467/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (3546318749061/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(836469049206889/292370000000000000 : ℚ), (0 : ℚ), (-1178784221430831/1129000000000000 : ℚ)]
          pairSlope := ![(-3291405148163/114207031250000 : ℚ), (-3271569777/50000000000 : ℚ), (21993381732867/11025390625000 : ℚ)]
          pairLower := ![(-931/5440 : ℚ), (-4/19 : ℚ), (917/1216 : ℚ)]
          pairUpper := ![(103/1408 : ℚ), (0 : ℚ), (349/384 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15240056103/10000000000000 : ℚ),(1905007013/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6447852271/400000000000 : ℚ),(20149538347/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19482947363/2500000000000 : ℚ),(77931789453/10000000000000 : ℚ)⟩, ⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(4602018307433/10000000000000 : ℚ),(2301009153717/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(940925157/1250000000000 : ℚ),(7527401257/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(7688808726081/10000000000000 : ℚ),(3844404363041/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (25/32 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-2381273847597/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (23754722069079/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2147970660320413/595610000000000000 : ℚ), (20539637617059/24470000000000000 : ℚ), (-1785951372643/1257812500000 : ℚ)]
          pairSlope := ![(16659688222749/1163300781250000 : ℚ), (-96592476189719/1529375000000000 : ℚ), (3043763872643/1257812500000 : ℚ)]
          pairLower := ![(-2219/21632 : ℚ), (-121/592 : ℚ), (1119/1280 : ℚ)]
          pairUpper := ![(13/88 : ℚ), (1/76 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8754683263/1250000000000 : ℚ),(14007493221/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(219951130269/5000000000000 : ℚ),(439902260539/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2671613987/1250000000000 : ℚ),(21372911897/10000000000000 : ℚ)⟩, ⟨(137483915337/10000000000000 : ℚ),(68741957669/5000000000000 : ℚ)⟩, ⟨(1739059031839/2500000000000 : ℚ),(6956236127357/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩, ⟨(2610077/312500000000 : ℚ),(16704493/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-894452274069/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (8828310231697/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1939758107360217/595610000000000000 : ℚ), (189493930471/244700000000000 : ℚ), (-916274540031/628906250000 : ℚ)]
          pairSlope := ![(61214490221599/4653203125000000 : ℚ), (-44613913405393/764687500000000 : ℚ), (1545180790031/628906250000 : ℚ)]
          pairLower := ![(-2219/21632 : ℚ), (-121/592 : ℚ), (1119/1280 : ℚ)]
          pairUpper := ![(13/88 : ℚ), (1/76 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31944724073/5000000000000 : ℚ),(63889448147/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(401286828713/10000000000000 : ℚ),(200643414357/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19072899787/10000000000000 : ℚ),(4768224947/2500000000000 : ℚ)⟩, ⟨(126991623353/10000000000000 : ℚ),(63495811677/5000000000000 : ℚ)⟩, ⟨(6909638419937/10000000000000 : ℚ),(3454819209969/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩, ⟨(67260891/10000000000000 : ℚ),(16815223/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-746170476143/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (11440228594239/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(296473770240351/215440000000000000 : ℚ), (-7019735673461/1030000000000000 : ℚ), (-8327702996349/5839843750000 : ℚ)]
            pairSlope := ![(-6394454299299/336625000000000 : ℚ), (-1327481633733/12875000000000 : ℚ), (14167546746349/5839843750000 : ℚ)]
            pairLower := ![(-1379/10880 : ℚ), (-4/19 : ℚ), (2133/2432 : ℚ)]
            pairUpper := ![(75/1408 : ℚ), (-3/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21946190473/10000000000000 : ℚ),(10973095237/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105928042539/5000000000000 : ℚ),(211856085079/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3783776723/1000000000000 : ℚ),(37837767231/10000000000000 : ℚ)⟩, ⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(1403471715943/2000000000000 : ℚ),(1754339644929/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3642824453/10000000000000 : ℚ),(1821412227/5000000000000 : ℚ)⟩, ⟨(4588126839/5000000000000 : ℚ),(9176253679/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-274317232053/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (4161304858667/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(265268623302503/215440000000000000 : ℚ), (-8202399619/1287500000000 : ℚ), (-34182490498763/23359375000000 : ℚ)]
            pairSlope := ![(-1158612787783/67325000000000 : ℚ), (-30801079987/321875000000 : ℚ), (57541865498763/23359375000000 : ℚ)]
            pairLower := ![(-1379/10880 : ℚ), (-4/19 : ℚ), (2133/2432 : ℚ)]
            pairUpper := ![(75/1408 : ℚ), (-3/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9797044001/5000000000000 : ℚ),(19594088003/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11821888803/625000000000 : ℚ),(189150220849/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(34124969331/10000000000000 : ℚ),(8531242333/2500000000000 : ℚ)⟩, ⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(3485740381611/5000000000000 : ℚ),(6971480763223/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1573008893/5000000000000 : ℚ),(3146017787/10000000000000 : ℚ)⟩, ⟨(8061548559/10000000000000 : ℚ),(100769357/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-516114595753/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (24987816674361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(513828415783587/413090000000000000 : ℚ), (0 : ℚ), (-31517568693251/21835937500000 : ℚ)]
            pairSlope := ![(266498721511/16136328125000 : ℚ), (-795347466107/25000000000000 : ℚ), (53353506193251/21835937500000 : ℚ)]
            pairLower := ![(-1159/21760 : ℚ), (-5/38 : ℚ), (4305/4864 : ℚ)]
            pairUpper := ![(21/176 : ℚ), (0 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9487400657/1250000000000 : ℚ),(75899205257/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462737345821/10000000000000 : ℚ),(231368672911/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1821026541/5000000000000 : ℚ),(3642053083/10000000000000 : ℚ)⟩, ⟨(5232549119/1250000000000 : ℚ),(41860392953/10000000000000 : ℚ)⟩, ⟨(719192072667/1000000000000 : ℚ),(7191920726671/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16072295071/5000000000000 : ℚ),(32144590143/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-194151340577/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (9300415813117/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(229157746176129/206545000000000000 : ℚ), (0 : ℚ), (-16174572814427/10917968750000 : ℚ)]
            pairSlope := ![(2408343151247/161363281250000 : ℚ), (-718648001513/25000000000000 : ℚ), (27092541564427/10917968750000 : ℚ)]
            pairLower := ![(-1159/21760 : ℚ), (-5/38 : ℚ), (4305/4864 : ℚ)]
            pairUpper := ![(21/176 : ℚ), (0 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6933976449/1000000000000 : ℚ),(69339764491/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422746173323/10000000000000 : ℚ),(105686543331/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3145339279/10000000000000 : ℚ),(39316741/125000000000 : ℚ)⟩, ⟨(18911789513/5000000000000 : ℚ),(37823579027/10000000000000 : ℚ)⟩, ⟨(7148153519533/10000000000000 : ℚ),(3574076759767/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(28903020041/10000000000000 : ℚ),(14451510021/5000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-7/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-81202328717/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-2830946325597/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-146241365195649/7390000000000000 : ℚ), (-9586117815117/370000000000000 : ℚ), (-527327598607/444335937500 : ℚ)]
        pairSlope := ![(-94089315695193/369500000000000 : ℚ), (-22237718155773/92500000000000 : ℚ), (971663536107/444335937500 : ℚ)]
        pairLower := ![(-11/28 : ℚ), (-57/164 : ℚ), (293/384 : ℚ)]
        pairUpper := ![(-7/85 : ℚ), (-5/41 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(298537973/1250000000000 : ℚ),(477660757/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10484986391/2000000000000 : ℚ),(13106232989/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(576479304191/10000000000000 : ℚ),(1125936141/19531250000 : ℚ)⟩, ⟨(963558894819/2000000000000 : ℚ),(301112154631/625000000000 : ℚ)⟩]
        upperPowers := ![⟨(1476534577/1250000000000 : ℚ),(11812276617/10000000000000 : ℚ)⟩, ⟨(17047967269/5000000000000 : ℚ),(34095934539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-28651356423/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-988298510551/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-140358840058281/7390000000000000 : ℚ), (-9186779861793/370000000000000 : ℚ), (-4315693076003/3554687500000 : ℚ)]
        pairSlope := ![(-89895788280963/369500000000000 : ℚ), (-5290203928141/23125000000000 : ℚ), (7870380576003/3554687500000 : ℚ)]
        pairLower := ![(-11/28 : ℚ), (-57/164 : ℚ), (293/384 : ℚ)]
        pairUpper := ![(-7/85 : ℚ), (-5/41 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2046525457/10000000000000 : ℚ),(1023262729/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4492265957/1000000000000 : ℚ),(44922659571/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(273404258827/5000000000000 : ℚ),(109361703531/2000000000000 : ℚ)⟩, ⟨(4753079615997/10000000000000 : ℚ),(2376539807999/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1303249531/1250000000000 : ℚ),(10425996249/10000000000000 : ℚ)⟩, ⟨(24552849/8000000000 : ℚ),(30691061251/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-106337499129/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (-3354845866119/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-228007632199177/24555000000000000 : ℚ), (-195056138255481/4565000000000000 : ℚ), (-2272110642707/2031250000000 : ℚ)]
        pairSlope := ![(-321525454998121/1534687500000000 : ℚ), (-8735955271147/28531250000000 : ℚ), (4303360642707/2031250000000 : ℚ)]
        pairLower := ![(-509/1376 : ℚ), (-61/160 : ℚ), (35/48 : ℚ)]
        pairUpper := ![(-1/22 : ℚ), (-13/79 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1563786751/5000000000000 : ℚ),(3127573503/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31063387649/5000000000000 : ℚ),(62126775299/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(341065856489/5000000000000 : ℚ),(682131712979/10000000000000 : ℚ)⟩, ⟨(740059437643/10000000000000 : ℚ),(185014859411/2500000000000 : ℚ)⟩, ⟨(4262185809723/10000000000000 : ℚ),(1065546452431/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(2373880001/10000000000000 : ℚ),(1186940001/5000000000000 : ℚ)⟩, ⟨(15313832777/2000000000000 : ℚ),(38284581943/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-37707869609/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (-47082327061/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-72525549623813/8185000000000000 : ℚ), (-376571084376593/9130000000000000 : ℚ), (-714522307121/625000000000 : ℚ)]
        pairSlope := ![(-102011700396199/511562500000000 : ℚ), (-16728534617171/57062500000000 : ℚ), (1339522307121/625000000000 : ℚ)]
        pairLower := ![(-509/1376 : ℚ), (-61/160 : ℚ), (35/48 : ℚ)]
        pairUpper := ![(-1/22 : ℚ), (-13/79 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(336677407/1250000000000 : ℚ),(2693419257/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53502644387/10000000000000 : ℚ),(13375661097/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(324521304101/5000000000000 : ℚ),(649042608203/10000000000000 : ℚ)⟩, ⟨(28208960669/400000000000 : ℚ),(352612008363/5000000000000 : ℚ)⟩, ⟨(32776588561/78125000000 : ℚ),(4195403335809/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2033937613/10000000000000 : ℚ),(1016968807/5000000000000 : ℚ)⟩, ⟨(34981604239/5000000000000 : ℚ),(69963208479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-359059381047/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (7218037518597/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(99706407819227/71310000000000000 : ℚ), (1381969583987/1165000000000000 : ℚ), (-560950095652193/505000000000000 : ℚ)]
          pairSlope := ![(-75577543343461/1114218750000000 : ℚ), (-27274620921051/582500000000000 : ℚ), (1637916540513/789062500000 : ℚ)]
          pairLower := ![(-1151/5312 : ℚ), (-5/28 : ℚ), (607/768 : ℚ)]
          pairUpper := ![(11/544 : ℚ), (1/41 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10560570029/10000000000000 : ℚ),(1056057003/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26733472291/2000000000000 : ℚ),(8354210091/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(160955786523/10000000000000 : ℚ),(40238946631/2500000000000 : ℚ)⟩, ⟨(47737792391/5000000000000 : ℚ),(95475584783/10000000000000 : ℚ)⟩, ⟨(2649135522349/5000000000000 : ℚ),(5298271044699/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(26646687/1000000000000 : ℚ),(266466871/10000000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-130226238321/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (2590187215143/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4609317003977/3565500000000000 : ℚ), (2527946279917/2330000000000000 : ℚ), (-572993509481391/505000000000000 : ℚ)]
          pairSlope := ![(-70026780504863/1114218750000000 : ℚ), (-5006920328123/116500000000000 : ℚ), (8277699673119/3945312500000 : ℚ)]
          pairLower := ![(-1151/5312 : ℚ), (-5/28 : ℚ), (607/768 : ℚ)]
          pairUpper := ![(11/544 : ℚ), (1/41 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2325468541/2500000000000 : ℚ),(1860374833/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58867891253/5000000000000 : ℚ),(117735782507/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7455340131/500000000000 : ℚ),(149106802621/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(654539044841/1250000000000 : ℚ),(5236312358729/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(219246621/10000000000000 : ℚ),(109623311/5000000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-892869878581/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (12808975703337/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(594581816433779/215555000000000000 : ℚ), (1381969583987/1165000000000000 : ℚ), (-2303957687149/1572265625000 : ℚ)]
          pairSlope := ![(-65335100577259/1684023437500000 : ℚ), (-27274620921051/582500000000000 : ℚ), (3876223312149/1572265625000 : ℚ)]
          pairLower := ![(-1911/10624 : ℚ), (-5/28 : ℚ), (1375/1536 : ℚ)]
          pairUpper := ![(1/17 : ℚ), (1/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1313043939/500000000000 : ℚ),(26260878781/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47440650753/2000000000000 : ℚ),(118601626883/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(97370205723/10000000000000 : ℚ),(24342551431/2500000000000 : ℚ)⟩, ⟨(47737792391/5000000000000 : ℚ),(95475584783/10000000000000 : ℚ)⟩, ⟨(7415851125233/10000000000000 : ℚ),(3707925562617/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(952396757/2000000000000 : ℚ),(2380991893/5000000000000 : ℚ)⟩, ⟨(442062409/10000000000000 : ℚ),(44206241/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-329341698809/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (4674689326109/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(270924604804839/107777500000000000 : ℚ), (2527946279917/2330000000000000 : ℚ), (-168955224557/112304687500 : ℚ)]
          pairSlope := ![(-120264458833239/3368046875000000 : ℚ), (-5006920328123/116500000000000 : ℚ), (281259912057/112304687500 : ℚ)]
          pairLower := ![(-1911/10624 : ℚ), (-5/28 : ℚ), (1375/1536 : ℚ)]
          pairUpper := ![(1/17 : ℚ), (1/41 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1470275441/625000000000 : ℚ),(23524407057/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212485878459/10000000000000 : ℚ),(10624293923/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2792702929/312500000000 : ℚ),(89366493729/10000000000000 : ℚ)⟩, ⟨(87595727873/10000000000000 : ℚ),(43797863937/5000000000000 : ℚ)⟩, ⟨(7374907487467/10000000000000 : ℚ),(1843726871867/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(4133000579/10000000000000 : ℚ),(206650029/500000000000 : ℚ)⟩, ⟨(45893841/1250000000000 : ℚ),(367150729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-136907981451/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (3933413386101/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-54285337361/1182800000000000 : ℚ), (19116539526031/53930000000000000 : ℚ), (-622371573459183/557000000000000 : ℚ)]
          pairSlope := ![(-77359247913549/924062500000000 : ℚ), (-98883585582751/1685312500000000 : ℚ), (2832464308333/1359863281250 : ℚ)]
          pairLower := ![(-13/56 : ℚ), (-63/328 : ℚ), (3455/4352 : ℚ)]
          pairUpper := ![(-1/1824 : ℚ), (1/166 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(805341067/2000000000000 : ℚ),(503338167/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72840988631/10000000000000 : ℚ),(9105123579/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(11624120557/1000000000000 : ℚ),(116241205571/10000000000000 : ℚ)⟩, ⟨(5362283184769/10000000000000 : ℚ),(536228318477/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(627/400000000000 : ℚ),(3919/2500000000000 : ℚ)⟩, ⟨(5066151/5000000000000 : ℚ),(10132303/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-48776045483/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (1386523431623/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-630789128733/14785000000000000 : ℚ), (1099692510839/3370625000000000 : ℚ), (-635798229423903/557000000000000 : ℚ)]
          pairSlope := ![(-17977943987073/231015625000000 : ℚ), (-182109899407887/3370625000000000 : ℚ), (45811445695029/21757812500000 : ℚ)]
          pairLower := ![(-13/56 : ℚ), (-63/328 : ℚ), (3455/4352 : ℚ)]
          pairUpper := ![(-1/1824 : ℚ), (1/166 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3484003247/10000000000000 : ℚ),(217750203/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(31511896173/5000000000000 : ℚ),(63023792347/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(107036879841/10000000000000 : ℚ),(53518439921/5000000000000 : ℚ)⟩, ⟨(662594332483/1250000000000 : ℚ),(1060150931973/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10769/10000000000000 : ℚ),(1077/1000000000000 : ℚ)⟩, ⟨(7846983/10000000000000 : ℚ),(980873/1250000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-24390856099/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (3657145277619/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8068820567493/2930000000000000 : ℚ), (-51213513629203/9610000000000000 : ℚ), (-12870012508553/8759765625000 : ℚ)]
            pairSlope := ![(-7104952148157/91562500000000 : ℚ), (-371098544416683/4204375000000000 : ℚ), (21629778133553/8759765625000 : ℚ)]
            pairLower := ![(-19/96 : ℚ), (-63/328 : ℚ), (7807/8704 : ℚ)]
            pairUpper := ![(-17/456 : ℚ), (-91/1328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3586890601/10000000000000 : ℚ),(1793445301/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16931228137/2500000000000 : ℚ),(67724912549/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(11624120557/1000000000000 : ℚ),(116241205571/10000000000000 : ℚ)⟩, ⟨(7455320219581/10000000000000 : ℚ),(3727660109791/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(694987537/5000000000000 : ℚ),(55599003/400000000000 : ℚ)⟩, ⟨(7190795809/10000000000000 : ℚ),(719079581/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-43355545097/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1286381002291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1869526376837/732500000000000 : ℚ), (-953103215623/192200000000000 : ℚ), (-677625156101/449218750000 : ℚ)]
            pairSlope := ![(-1639505696823/22890625000000 : ℚ), (-1530560936181/18769531250000 : ℚ), (1126843906101/449218750000 : ℚ)]
            pairLower := ![(-19/96 : ℚ), (-63/328 : ℚ), (7807/8704 : ℚ)]
            pairUpper := ![(-17/456 : ℚ), (-91/1328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(387103081/1250000000000 : ℚ),(3096824649/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2923593187/500000000000 : ℚ),(58471863741/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(107036879841/10000000000000 : ℚ),(53518439921/5000000000000 : ℚ)⟩, ⟨(1853721877383/2500000000000 : ℚ),(7414887509533/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1179183019/10000000000000 : ℚ),(58959151/500000000000 : ℚ)⟩, ⟨(6288819393/10000000000000 : ℚ),(3144409697/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-206387555941/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (14031247420773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(116861104043/141250000000000 : ℚ), (9458119104399/65530000000000000 : ℚ), (-12151024871831/8188476562500 : ℚ)]
            pairSlope := ![(-356934673113/17656250000000 : ℚ), (-19487823404893/819125000000000 : ℚ), (20339501434331/8188476562500 : ℚ)]
            pairLower := ![(-23/192 : ℚ), (-75/656 : ℚ), (15731/17408 : ℚ)]
            pairUpper := ![(2/57 : ℚ), (1/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15175555583/5000000000000 : ℚ),(30351111167/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(259837915199/10000000000000 : ℚ),(162398697/6250000000 : ℚ)⟩]
            lowerPowers := ![⟨(8122539807/2500000000000 : ℚ),(32490159229/10000000000000 : ℚ)⟩, ⟨(28643431457/10000000000000 : ℚ),(14321715729/5000000000000 : ℚ)⟩, ⟨(7607117478313/10000000000000 : ℚ),(3803558739157/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1180100183/10000000000000 : ℚ),(147512523/1250000000000 : ℚ)⟩, ⟨(5066151/5000000000000 : ℚ),(10132303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-76331927719/16000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (1026901535231/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(522033956189/706250000000000 : ℚ), (1059805431519/8191250000000000 : ℚ), (-6238845648077/4094238281250 : ℚ)]
            pairSlope := ![(-804310478949/44140625000000 : ℚ), (-349721419889/16382500000000 : ℚ), (10333083929327/4094238281250 : ℚ)]
            pairLower := ![(-23/192 : ℚ), (-75/656 : ℚ), (15731/17408 : ℚ)]
            pairUpper := ![(2/57 : ℚ), (1/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5452280551/2000000000000 : ℚ),(6815350689/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29173339069/1250000000000 : ℚ),(233386712553/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(29219526241/10000000000000 : ℚ),(14609763121/5000000000000 : ℚ)⟩, ⟨(25699987733/10000000000000 : ℚ),(12849993867/5000000000000 : ℚ)⟩, ⟨(302747445371/400000000000 : ℚ),(1892171533569/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(998105927/10000000000000 : ℚ),(124763241/1250000000000 : ℚ)⟩, ⟨(7846983/10000000000000 : ℚ),(980873/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (27/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-11206938511/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (2241253944369/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-69361706048109/45085000000000000 : ℚ), (-36442156287889/4198000000000000 : ℚ), (-76816784527064213/74810000000000000 : ℚ)]
            pairSlope := ![(-3007196047097/44028320312500 : ℚ), (-14983414818801/131187500000000 : ℚ), (144513108925029/73056640625000 : ℚ)]
            pairLower := ![(-233/1216 : ℚ), (-45/208 : ℚ), (73/96 : ℚ)]
            pairUpper := ![(-65/2816 : ℚ), (-7/79 : ℚ), (15731/17408 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1648079191/10000000000000 : ℚ),(206009899/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41504702673/10000000000000 : ℚ),(20752351337/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(115488923829/10000000000000 : ℚ),(11548892383/1000000000000 : ℚ)⟩, ⟨(80144327147/5000000000000 : ℚ),(32057730859/2000000000000 : ℚ)⟩, ⟨(2386763553617/5000000000000 : ℚ),(954705421447/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(76188233/2000000000000 : ℚ),(190470583/5000000000000 : ℚ)⟩, ⟨(1799208833/1250000000000 : ℚ),(2878734133/2000000000000 : ℚ)⟩, ⟨(7607117478313/10000000000000 : ℚ),(3803558739157/5000000000000 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-19635870097/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (155415389789/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-128084580569929/90170000000000000 : ℚ), (-85426571712669/10495000000000000 : ℚ), (-39177306907725219/37405000000000000 : ℚ)]
            pairSlope := ![(-5539328891283/88056640625000 : ℚ), (-69695473680807/655937500000000 : ℚ), (72932147713479/36528320312500 : ℚ)]
            pairLower := ![(-233/1216 : ℚ), (-45/208 : ℚ), (73/96 : ℚ)]
            pairUpper := ![(-65/2816 : ℚ), (-7/79 : ℚ), (15731/17408 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(350640537/2500000000000 : ℚ),(1402562149/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35321679497/10000000000000 : ℚ),(17660839749/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2126627607/200000000000 : ℚ),(106331380351/10000000000000 : ℚ)⟩, ⟨(148477361627/10000000000000 : ℚ),(37119340407/2500000000000 : ℚ)⟩, ⟨(4708601910217/10000000000000 : ℚ),(2354300955109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(157758201/5000000000000 : ℚ),(315516403/10000000000000 : ℚ)⟩, ⟨(2550205069/2000000000000 : ℚ),(6375512673/5000000000000 : ℚ)⟩, ⟨(302747445371/400000000000 : ℚ),(1892171533569/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-762953866529/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (11601577922751/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(22575616664937/21695000000000000 : ℚ), (-596503889597/1277187500000000 : ℚ), (-1869170772470043/1754000000000000 : ℚ)]
            pairSlope := ![(-2670663918967/169492187500000 : ℚ), (-23941444563621/638593750000000 : ℚ), (13860977889537/6851562500000 : ℚ)]
            pairLower := ![(-277/2432 : ℚ), (-57/416 : ℚ), (149/192 : ℚ)]
            pairUpper := ![(17/352 : ℚ), (-1/79 : ℚ), (1981/2176 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11219909801/5000000000000 : ℚ),(22439819603/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(107422017803/5000000000000 : ℚ),(214844035607/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(28352655163/10000000000000 : ℚ),(7088163791/2500000000000 : ℚ)⟩, ⟨(46699272781/10000000000000 : ℚ),(23349636391/5000000000000 : ℚ)⟩, ⟨(630375927583/1250000000000 : ℚ),(1008601484133/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2796062637/10000000000000 : ℚ),(1398031319/5000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(3880423111267/5000000000000 : ℚ),(1552169244507/2000000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-280602928967/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (844346642931/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4018284324011/4339000000000000 : ℚ), (-8658384185713/20435000000000000 : ℚ), (-1192409327902363/1096250000000000 : ℚ)]
            pairSlope := ![(-962710417251/67796875000000 : ℚ), (-21680440334163/638593750000000 : ℚ), (139996079638533/68515625000000 : ℚ)]
            pairLower := ![(-277/2432 : ℚ), (-57/416 : ℚ), (149/192 : ℚ)]
            pairUpper := ![(17/352 : ℚ), (-1/79 : ℚ), (1981/2176 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20043066353/10000000000000 : ℚ),(10021533177/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95948482151/5000000000000 : ℚ),(191896964303/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6358571431/2500000000000 : ℚ),(1017371429/400000000000 : ℚ)⟩, ⟨(42281383923/10000000000000 : ℚ),(10570345981/2500000000000 : ℚ)⟩, ⟨(4979478473061/10000000000000 : ℚ),(2489739236531/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2402936029/10000000000000 : ℚ),(240293603/1000000000000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(1931124910611/2500000000000 : ℚ),(1544899928489/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-338487059731/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (6954811680519/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(11441560975287/13913000000000000 : ℚ), (-36442156287889/4198000000000000 : ℚ), (-514924671391/359375000000 : ℚ)]
            pairSlope := ![(-37583171304723/1086953125000000 : ℚ), (-14983414818801/131187500000000 : ℚ), (874299671391/359375000000 : ℚ)]
            pairLower := ![(-1099/7296 : ℚ), (-45/208 : ℚ), (169/192 : ℚ)]
            pairUpper := ![(1/44 : ℚ), (-7/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1991100351/2000000000000 : ℚ),(2488875439/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64396404449/5000000000000 : ℚ),(128792808899/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(30153292843/5000000000000 : ℚ),(60306585687/10000000000000 : ℚ)⟩, ⟨(80144327147/5000000000000 : ℚ),(32057730859/2000000000000 : ℚ)⟩, ⟨(7085667762029/10000000000000 : ℚ),(708566776203/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(365323637/10000000000000 : ℚ),(182661819/5000000000000 : ℚ)⟩, ⟨(1799208833/1250000000000 : ℚ),(2878734133/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-122630857731/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (498600682239/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(25930191011499/34782500000000000 : ℚ), (-85426571712669/10495000000000000 : ℚ), (-5743946909/3906250000 : ℚ)]
            pairSlope := ![(-4276001438643/135869140625000 : ℚ), (-69695473680807/655937500000000 : ℚ), (9650196909/3906250000 : ℚ)]
            pairLower := ![(-1099/7296 : ℚ), (-45/208 : ℚ), (169/192 : ℚ)]
            pairUpper := ![(1/44 : ℚ), (-7/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8759346979/10000000000000 : ℚ),(437967349/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14164792109/1250000000000 : ℚ),(113318336873/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(54860578707/10000000000000 : ℚ),(13715144677/2500000000000 : ℚ)⟩, ⟨(148477361627/10000000000000 : ℚ),(37119340407/2500000000000 : ℚ)⟩, ⟨(7040606281239/10000000000000 : ℚ),(176015157031/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(60469327/2000000000000 : ℚ),(75586659/2500000000000 : ℚ)⟩, ⟨(2550205069/2000000000000 : ℚ),(6375512673/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-1666694320657/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (18975215200239/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(64783535936991/53450000000000000 : ℚ), (-596503889597/1277187500000000 : ℚ), (-4870357159987/3359375000000 : ℚ)]
            pairSlope := ![(379539885417/104394531250000 : ℚ), (-23941444563621/638593750000000 : ℚ), (8229732159987/3359375000000 : ℚ)]
            pairLower := ![(-1103/14592 : ℚ), (-57/416 : ℚ), (341/384 : ℚ)]
            pairUpper := ![(1/11 : ℚ), (-1/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24510210597/5000000000000 : ℚ),(9804084239/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175696437039/5000000000000 : ℚ),(351392874079/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146441407/156250000000 : ℚ),(9372250049/10000000000000 : ℚ)⟩, ⟨(46699272781/10000000000000 : ℚ),(23349636391/5000000000000 : ℚ)⟩, ⟨(725675594667/1000000000000 : ℚ),(7256755946671/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7712758879/5000000000000 : ℚ),(15425517759/10000000000000 : ℚ)⟩, ⟨(15046547/2000000000000 : ℚ),(2351023/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-621919649593/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (7005591913507/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1117989290623/1043945312500000 : ℚ), (-8658384185713/20435000000000000 : ℚ), (-4999246042339/3359375000000 : ℚ)]
            pairSlope := ![(853611568293/260986328125000 : ℚ), (-21680440334163/638593750000000 : ℚ), (8358621042339/3359375000000 : ℚ)]
            pairLower := ![(-1103/14592 : ℚ), (-57/416 : ℚ), (341/384 : ℚ)]
            pairUpper := ![(1/11 : ℚ), (-1/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2776427007/625000000000 : ℚ),(44422832113/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79608999017/2500000000000 : ℚ),(318435996069/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8236958947/10000000000000 : ℚ),(2059239737/2500000000000 : ℚ)⟩, ⟨(42281383923/10000000000000 : ℚ),(10570345981/2500000000000 : ℚ)⟩, ⟨(3606896492943/5000000000000 : ℚ),(7213792985887/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13682646783/10000000000000 : ℚ),(53447839/39062500000 : ℚ)⟩, ⟨(12093597/2000000000000 : ℚ),(30233993/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (7/8 : ℚ)
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-30078619818607/40000000000000 : ℚ), (-17/10 : ℚ), (-5196964083/200000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (64621468703439/40000000000000 : ℚ), (27/10 : ℚ), (501496566921/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-303777231840257/71350000000000000 : ℚ), (-330191306945061/30955000000000000 : ℚ), (-50101575569561521/48065000000000000 : ℚ)]
            pairSlope := ![(-797684924944/8709716796875 : ℚ), (-6065837446263/48367187500000 : ℚ), (46841697092353/23469238281250 : ℚ)]
            pairLower := ![(-583/2752 : ℚ), (-71/320 : ℚ), (835/1088 : ℚ)]
            pairUpper := ![(-51/1024 : ℚ), (-131/1288 : ℚ), (3709/4096 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(4423326443911/10000000000000 : ℚ),(552915805489/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152851883/10000000000000 : ℚ),(38212971/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(747933665549/1250000000000 : ℚ),(5983469324393/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9286973461/10000000000000 : ℚ),(4643486731/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(946529939/62500000000 : ℚ),(151444790241/10000000000000 : ℚ)⟩, ⟨(171590247269/10000000000000 : ℚ),(17159024727/1000000000000 : ℚ)⟩, ⟨(978780846097/2000000000000 : ℚ),(2446952115243/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(94946643/312500000000 : ℚ),(3038292577/10000000000000 : ℚ)⟩, ⟨(20886211337/10000000000000 : ℚ),(10443105669/5000000000000 : ℚ)⟩, ⟨(3824649088547/5000000000000 : ℚ),(1529859635419/2000000000000 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-60998172466809/80000000000000 : ℚ), (-7/4 : ℚ), (-1742684087/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (129662844813359/80000000000000 : ℚ), (11/4 : ℚ), (166385974579/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-141464153748121/35675000000000000 : ℚ), (-620962757491171/61910000000000000 : ℚ), (-102236191843669861/96130000000000000 : ℚ)]
            pairSlope := ![(-5913475536227/69677734375000 : ℚ), (-22623110441281/193468750000000 : ℚ), (47291695407937/23469238281250 : ℚ)]
            pairLower := ![(-583/2752 : ℚ), (-71/320 : ℚ), (835/1088 : ℚ)]
            pairUpper := ![(-51/1024 : ℚ), (-131/1288 : ℚ), (3709/4096 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(272313269941/625000000000 : ℚ),(4357012319057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124477433/10000000000000 : ℚ),(62238717/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(2946882836667/5000000000000 : ℚ),(1178753134667/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1890749711/2500000000000 : ℚ),(1512599769/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(140137815809/10000000000000 : ℚ),(14013781581/1000000000000 : ℚ)⟩, ⟨(159146839579/10000000000000 : ℚ),(7957341979/500000000000 : ℚ)⟩, ⟨(2414784333891/5000000000000 : ℚ),(4829568667783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(65378223/250000000000 : ℚ),(2615128921/10000000000000 : ℚ)⟩, ⟨(9315312829/5000000000000 : ℚ),(18630625659/10000000000000 : ℚ)⟩, ⟨(7611433103543/10000000000000 : ℚ),(951429137943/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-160244683945883/200000000000000 : ℚ), (-17/10 : ℚ), (-407064788887/200000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (336276661991247/200000000000000 : ℚ), (27/10 : ℚ), (7811460203409/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(135533871923/200000000000000 : ℚ), (-62655736692449/60455000000000000 : ℚ), (-12176921588861859/11270000000000000 : ℚ)]
            pairSlope := ![(-42531473681/1562500000000 : ℚ), (-8234246661683/188921875000000 : ℚ), (44899723665081/22011718750000 : ℚ)]
            pairLower := ![(-17/128 : ℚ), (-91/640 : ℚ), (1703/2176 : ℚ)]
            pairUpper := ![(3/128 : ℚ), (-4/161 : ℚ), (467/512 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(4713078939583/10000000000000 : ℚ),(73641858431/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11972493789/10000000000000 : ℚ),(1197249379/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(622734559243/1000000000000 : ℚ),(6227345592431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144656670433/10000000000000 : ℚ),(72328335217/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(12902261451/2500000000000 : ℚ),(10321809161/2000000000000 : ℚ)⟩, ⟨(515941597139/1000000000000 : ℚ),(5159415971391/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(396972543/10000000000000 : ℚ),(775337/19531250000 : ℚ)⟩, ⟨(464656601/10000000000000 : ℚ),(232328301/5000000000000 : ℚ)⟩, ⟨(7800576186983/10000000000000 : ℚ),(975072023373/1250000000000 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-13014060833121/16000000000000 : ℚ), (-7/4 : ℚ), (-147980661357/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (27021268428429/16000000000000 : ℚ), (11/4 : ℚ), (2809657960043/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(122013982817/200000000000000 : ℚ), (-28545667725839/30227500000000000 : ℚ), (-12431965229826521/11270000000000000 : ℚ)]
            pairSlope := ![(-38477690539/1562500000000 : ℚ), (-7474745238499/188921875000000 : ℚ), (45359464114429/22011718750000 : ℚ)]
            pairLower := ![(-17/128 : ℚ), (-91/640 : ℚ), (1703/2176 : ℚ)]
            pairUpper := ![(3/128 : ℚ), (-4/161 : ℚ), (467/512 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(464787886897/1000000000000 : ℚ),(4647878868971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5285023619/5000000000000 : ℚ),(10570047239/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(6141197370097/10000000000000 : ℚ),(3070598685049/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7981982841/625000000000 : ℚ),(127711725457/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(23406630791/5000000000000 : ℚ),(46813261583/10000000000000 : ℚ)⟩, ⟨(1274143491837/2500000000000 : ℚ),(5096573967349/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(329045559/10000000000000 : ℚ),(8226139/250000000000 : ℚ)⟩, ⟨(386272523/10000000000000 : ℚ),(96568131/2500000000000 : ℚ)⟩, ⟨(1552955547757/2000000000000 : ℚ),(3882388869393/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-11/32 : ℚ)
        (.cell
          { offset := ![(-5373546437727/40000000000000 : ℚ), (-53197396604109/40000000000000 : ℚ), (-17/10 : ℚ), (-22034903993/40000000000000 : ℚ)]
            slope := ![(-21848207633829/40000000000000 : ℚ), (462661724224629/200000000000000 : ℚ), (27/10 : ℚ), (137222566587/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15289214239/36640000000000 : ℚ), (-330191306945061/30955000000000000 : ℚ), (-28471755367277/19765625000000 : ℚ)]
            pairSlope := ![(-1920514425181/35781250000000 : ℚ), (-6065837446263/48367187500000 : ℚ), (48237380367277/19765625000000 : ℚ)]
            pairLower := ![(-959/5504 : ℚ), (-71/320 : ℚ), (1923/2176 : ℚ)]
            pairUpper := ![(-1/128 : ℚ), (-131/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩, ⟨(3911573279713/5000000000000 : ℚ),(7823146559427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(202526691/625000000000 : ℚ),(3240427057/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2022982188317/10000000000000 : ℚ),(1011491094159/5000000000000 : ℚ)⟩, ⟨(8567809707863/10000000000000 : ℚ),(1070976213483/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15882241503/2500000000000 : ℚ),(63528966013/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8934669479/1000000000000 : ℚ),(89346694791/10000000000000 : ℚ)⟩, ⟨(171590247269/10000000000000 : ℚ),(17159024727/1000000000000 : ℚ)⟩, ⟨(3581253518609/5000000000000 : ℚ),(7162507037219/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(20886211337/10000000000000 : ℚ),(10443105669/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-10555240450479/80000000000000 : ℚ), (-109027256734673/80000000000000 : ℚ), (-7/4 : ℚ), (-39094153039/80000000000000 : ℚ)]
            slope := ![(-8492444888147/16000000000000 : ℚ), (187636825035759/80000000000000 : ℚ), (11/4 : ℚ), (1204414542947/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-876278895337/2290000000000000 : ℚ), (-620962757491171/61910000000000000 : ℚ), (-29221939204413/19765625000000 : ℚ)]
            pairSlope := ![(-5499698667/111816406250 : ℚ), (-22623110441281/193468750000000 : ℚ), (48987564204413/19765625000000 : ℚ)]
            pairLower := ![(-959/5504 : ℚ), (-71/320 : ℚ), (1923/2176 : ℚ)]
            pairUpper := ![(-1/128 : ℚ), (-131/1288 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩, ⟨(1946915298833/2500000000000 : ℚ),(7787661195333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2792439501/10000000000000 : ℚ),(1396219751/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(965050555471/5000000000000 : ℚ),(1930101110943/10000000000000 : ℚ)⟩, ⟨(4264473296267/5000000000000 : ℚ),(1705789318507/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13686528897/2500000000000 : ℚ),(54746115589/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40936009493/5000000000000 : ℚ),(81872018987/10000000000000 : ℚ)⟩, ⟨(159146839579/10000000000000 : ℚ),(7957341979/500000000000 : ℚ)⟩, ⟨(711837857621/1000000000000 : ℚ),(7118378576211/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(9315312829/5000000000000 : ℚ),(18630625659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-12806419085709/200000000000000 : ℚ), (-270620702675719/200000000000000 : ℚ), (-17/10 : ℚ), (-197802265377/40000000000000 : ℚ)]
            slope := ![(-68512359690477/200000000000000 : ℚ), (467720271774549/200000000000000 : ℚ), (27/10 : ℚ), (2732173011783/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(439662164119/410000000000000 : ℚ), (-62655736692449/60455000000000000 : ℚ), (-672983440669/461914062500 : ℚ)]
            pairSlope := ![(-6553066811/800781250000 : ℚ), (-8234246661683/188921875000000 : ℚ), (1134897503169/461914062500 : ℚ)]
            pairLower := ![(-25/256 : ℚ), (-91/640 : ℚ), (3879/4352 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (-4/161 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(7959432431637/10000000000000 : ℚ),(3979716215819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7272142109/2500000000000 : ℚ),(29088568437/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(50749896067/400000000000 : ℚ),(317186850419/2500000000000 : ℚ)⟩, ⟨(8661486514343/10000000000000 : ℚ),(1082685814293/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63244745643/2500000000000 : ℚ),(252978982573/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4678753077/2500000000000 : ℚ),(18715012309/10000000000000 : ℚ)⟩, ⟨(12902261451/2500000000000 : ℚ),(10321809161/2000000000000 : ℚ)⟩, ⟨(7329652933719/10000000000000 : ℚ),(183241323343/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(464656601/10000000000000 : ℚ),(232328301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-992511403959/16000000000000 : ℚ), (-110962087739157/80000000000000 : ℚ), (-7/4 : ℚ), (-365495706349/80000000000000 : ℚ)]
            slope := ![(-26267970991889/80000000000000 : ℚ), (189749044526151/80000000000000 : ℚ), (11/4 : ℚ), (4995040544989/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(388630387517/410000000000000 : ℚ), (-28545667725839/30227500000000000 : ℚ), (-13817057655791/9238281250000 : ℚ)]
            pairSlope := ![(-5888596093/800781250000 : ℚ), (-7474745238499/188921875000000 : ℚ), (23055338905791/9238281250000 : ℚ)]
            pairLower := ![(-25/256 : ℚ), (-91/640 : ℚ), (3879/4352 : ℚ)]
            pairUpper := ![(1/16 : ℚ), (-4/161 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(3962931704969/5000000000000 : ℚ),(7925863409939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13053418083/5000000000000 : ℚ),(26106836167/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1193998681449/10000000000000 : ℚ),(23879973629/200000000000 : ℚ)⟩, ⟨(862495656937/1000000000000 : ℚ),(8624956569371/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227047297499/10000000000000 : ℚ),(90818919/4000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8330002343/5000000000000 : ℚ),(16660004687/10000000000000 : ℚ)⟩, ⟨(23406630791/5000000000000 : ℚ),(46813261583/10000000000000 : ℚ)⟩, ⟨(7287607187553/10000000000000 : ℚ),(3643803593777/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(386272523/10000000000000 : ℚ),(96568131/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,-5/8,1/2] : Fin 4 → ℝ) i) ((![7/8,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,1/2,-5/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,1/2,-5/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart012
end

section
namespace HlawkaHalfFarEta12CoverPart013
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (-5/8 : ℚ)) 0 (7/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 3 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellData : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 0 (15/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-7552783876969/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (-9826793817849/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21519946398001/130000000000000 : ℚ), (-12100215410221/434375000000000 : ℚ), (17155907589253/1910000000000000 : ℚ)]
          pairSlope := ![(-1451605637559/2031250000000 : ℚ), (-59764584817399/217187500000000 : ℚ), (2141317001691/3730468750000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-11/28 : ℚ), (-1/64 : ℚ)]
          pairUpper := ![(-193/704 : ℚ), (-39/352 : ℚ), (187/256 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111070351131/5000000000000 : ℚ),(222140702263/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(909888316467/10000000000000 : ℚ),(227472079117/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(303779564131/10000000000000 : ℚ),(75944891033/2500000000000 : ℚ)⟩, ⟨(6578838969/2500000000000 : ℚ),(26315355877/10000000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-2898265577463/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (-18654893408239/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-404652514863451/2470000000000000 : ℚ), (-93129035366751/3475000000000000 : ℚ), (16884328413739/1910000000000000 : ℚ)]
          pairSlope := ![(-1691979540757/2412109375000 : ℚ), (-14288864520777/54296875000000 : ℚ), (2107965036317/3730468750000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-11/28 : ℚ), (-1/64 : ℚ)]
          pairUpper := ![(-193/704 : ℚ), (-39/352 : ℚ), (187/256 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(207018969817/10000000000000 : ℚ),(103509484909/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(423974850187/5000000000000 : ℚ),(6783597603/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(142373050857/5000000000000 : ℚ),(56949220343/2000000000000 : ℚ)⟩, ⟨(23574112121/10000000000000 : ℚ),(11787056061/5000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-1970818914079/200000000000000 : ℚ), (-17/10 : ℚ), (-11191915264573/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (-21087152219493/200000000000000 : ℚ), (27/10 : ℚ), (-62939157357807/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7608036661833/40000000000000 : ℚ), (-807612212839/16000000000000 : ℚ), (-57956531415029/1390000000000000 : ℚ)]
          pairSlope := ![(-3770486046481/5000000000000 : ℚ), (-338804879963/1000000000000 : ℚ), (1033805529687/1737500000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-71/176 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-27/88 : ℚ), (-31/176 : ℚ), (155/224 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(57965262177/10000000000000 : ℚ),(28982631089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1285835853/39062500000 : ℚ),(329173978369/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(390502818879/10000000000000 : ℚ),(1220321309/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116553995107/1000000000000 : ℚ),(1165539951071/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(82339636249/2000000000000 : ℚ),(205849090623/5000000000000 : ℚ)⟩, ⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(3700206277113/10000000000000 : ℚ),(1850103138557/5000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-737688514581/80000000000000 : ℚ), (-7/4 : ℚ), (-4326118871323/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (-7809514500051/80000000000000 : ℚ), (11/4 : ℚ), (-24071034857903/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-52792310215879/280000000000000 : ℚ), (-610865909917/12500000000000 : ℚ), (-28515316038053/695000000000000 : ℚ)]
          pairSlope := ![(-5186996530771/7000000000000 : ℚ), (-63543038713/195312500000 : ℚ), (6344897243349/10859375000000 : ℚ)]
          pairLower := ![(-5/8 : ℚ), (-71/176 : ℚ), (1/14 : ℚ)]
          pairUpper := ![(-27/88 : ℚ), (-31/176 : ℚ), (155/224 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(26346018377/5000000000000 : ℚ),(10538407351/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(309008490807/10000000000000 : ℚ),(38626061351/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(17748896591/500000000000 : ℚ),(354977931821/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(547068974043/5000000000000 : ℚ),(1094137948087/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(388081556101/10000000000000 : ℚ),(194040778051/5000000000000 : ℚ)⟩, ⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(726540979721/2000000000000 : ℚ),(1816352449303/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/2 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-651542474259/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (-2100789094473/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-41141779385457/1030000000000000 : ℚ), (2680696952657/970000000000000 : ℚ), (-35786146140569/155000000000000 : ℚ)]
          pairSlope := ![(-169275917307/502929687500 : ℚ), (-2360230551701/30312500000000 : ℚ), (2268410148763/2421875000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-85/352 : ℚ), (9/32 : ℚ)]
          pairUpper := ![(-11/84 : ℚ), (3/88 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19163013947/10000000000000 : ℚ),(4790753487/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194517508747/10000000000000 : ℚ),(48629377187/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5165545491/1250000000000 : ℚ),(41324363929/10000000000000 : ℚ)⟩, ⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-238928032739/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (-30489241651/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-39817044794151/1030000000000000 : ℚ), (2488784803841/970000000000000 : ℚ), (-71391560633177/310000000000000 : ℚ)]
          pairSlope := ![(-13024196703/40234375000 : ℚ), (-2199400149947/30312500000000 : ℚ), (2246164259787/2421875000000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-85/352 : ℚ), (9/32 : ℚ)]
          pairUpper := ![(-11/84 : ℚ), (3/88 : ℚ), (49/64 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17066288051/10000000000000 : ℚ),(4266572013/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86617163781/5000000000000 : ℚ),(173234327563/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(18665165791/5000000000000 : ℚ),(37330331583/10000000000000 : ℚ)⟩, ⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-139008713/40000000000000 : ℚ), (-17/10 : ℚ), (-1077005666901/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (-141298259247/200000000000000 : ℚ), (27/10 : ℚ), (-14414016902247/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-18499885896539/580000000000000 : ℚ), (-18864133855533/16970000000000000 : ℚ), (-11359614926177/187500000000000 : ℚ)]
          pairSlope := ![(-11534252307347/36250000000000 : ℚ), (-9960462262443/106062500000000 : ℚ), (225956150501/366210937500 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-85/352 : ℚ), (13/128 : ℚ)]
          pairUpper := ![(-19/176 : ℚ), (-1/84 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2555307/1250000000000 : ℚ),(20442457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1583831863/500000000000 : ℚ),(31676637261/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(261663443/1000000000000 : ℚ),(2616634431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26692623893/1000000000000 : ℚ),(266926238931/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(43131633247/2000000000000 : ℚ),(53914541559/2500000000000 : ℚ)⟩, ⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩, ⟨(6374497/1000000000000 : ℚ),(63744971/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-224543589/80000000000000 : ℚ), (-7/4 : ℚ), (-398643325693/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (-45165334797/80000000000000 : ℚ), (11/4 : ℚ), (-5278752962923/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17873286981107/580000000000000 : ℚ), (-17585168075769/16970000000000000 : ℚ), (-44758970158529/750000000000000 : ℚ)]
          pairSlope := ![(-11084713091903/36250000000000 : ℚ), (-46388598532353/530312500000000 : ℚ), (1775029773529/2929687500000 : ℚ)]
          pairLower := ![(-7/16 : ℚ), (-85/352 : ℚ), (13/128 : ℚ)]
          pairUpper := ![(-19/176 : ℚ), (-1/84 : ℚ), (11/16 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(8019413/5000000000000 : ℚ),(16038827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14237261631/5000000000000 : ℚ),(28474523263/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(2052969763/10000000000000 : ℚ),(513242441/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14996457281/625000000000 : ℚ),(239943316497/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(200867521637/10000000000000 : ℚ),(100433760819/5000000000000 : ℚ)⟩, ⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩, ⟨(25538887/5000000000000 : ℚ),(2043111/400000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cellData) reserveBounds (by decide +kernel)

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-5/8,0] : Fin 4 → ℝ) i) ((![1,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![7/8,0,-5/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![7/8,0,-5/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart013
end

section
namespace HlawkaHalfFarEta12CoverPart052
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (7/8 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (1/2 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-28869726121771/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (114297728739741/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5759883609493/267500000000000 : ℚ), (-2711230013015009/18872500000000000 : ℚ), (-746292917997509/950000000000000 : ℚ)]
          pairSlope := ![(6734830192449/33437500000000 : ℚ), (27449646097401/47181250000000 : ℚ), (6304522249929/3710937500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (29/85 : ℚ), (61/96 : ℚ)]
          pairUpper := ![(183/608 : ℚ), (329/704 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169821918363/2000000000000 : ℚ),(106138698977/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2116624606291/10000000000000 : ℚ),(529156151573/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(734849214011/2500000000000 : ℚ),(587879371209/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(195455674101/5000000000000 : ℚ),(390911348203/10000000000000 : ℚ)⟩, ⟨(128227963461/1000000000000 : ℚ),(1282279634611/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-454273882973/3200000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (44486938214873/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4393414150621/214000000000000 : ℚ), (-2667645117411649/18872500000000000 : ℚ), (-757804807470719/950000000000000 : ℚ)]
          pairSlope := ![(1592609686797/8359375000000 : ℚ), (6683331716413/11795312500000 : ℚ), (6336807040119/3710937500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (29/85 : ℚ), (61/96 : ℚ)]
          pairUpper := ![(183/608 : ℚ), (329/704 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16224067249/200000000000 : ℚ),(811203362451/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2022133555221/10000000000000 : ℚ),(1011066777611/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(1436749847659/5000000000000 : ℚ),(2873499695319/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(46016720759/1250000000000 : ℚ),(368133766073/10000000000000 : ℚ)⟩, ⟨(246884544139/2000000000000 : ℚ),(154302840087/1250000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-44008166312337/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (149044815222039/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7790892519057/126250000000000 : ℚ), (-142727474131917/650000000000000 : ℚ), (-529473916155617/610000000000000 : ℚ)]
          pairSlope := ![(1410831565499/3945312500000 : ℚ), (15326345697861/20312500000000 : ℚ), (6000939556293/3335937500000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (7/17 : ℚ), (259/384 : ℚ)]
          pairUpper := ![(117/304 : ℚ), (17/32 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(647178916357/5000000000000 : ℚ),(258871566543/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1380044585389/5000000000000 : ℚ),(2760089170779/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(107910841421/312500000000 : ℚ),(3453146925473/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151835438011/2000000000000 : ℚ),(94897148757/1250000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-17447730883013/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (11693172371969/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6044755903829/101000000000000 : ℚ), (-141513341332763/650000000000000 : ℚ), (-67319162805881/76250000000000 : ℚ)]
          pairSlope := ![(2168755927371/6312500000000 : ℚ), (7519583745217/10156250000000 : ℚ), (755156899527/416992187500 : ℚ)]
          pairLower := ![(7/32 : ℚ), (7/17 : ℚ), (259/384 : ℚ)]
          pairUpper := ![(117/304 : ℚ), (17/32 : ℚ), (287/320 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(623133245821/5000000000000 : ℚ),(1246266491643/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2657539175447/10000000000000 : ℚ),(332192396931/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(3385817023271/10000000000000 : ℚ),(423227127909/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(723783644239/10000000000000 : ℚ),(9047295553/125000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-23401248242243/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (100141268006511/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4390099062617/212250000000000 : ℚ), (-263639399982599/2340000000000000 : ℚ), (-359314427293621/485000000000000 : ℚ)]
          pairSlope := ![(25818390868831/132656250000000 : ℚ), (11718752068969/23400000000000 : ℚ), (12432912151329/7578125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (53/172 : ℚ), (79/128 : ℚ)]
          pairUpper := ![(1481/5056 : ℚ), (19/44 : ℚ), (167/192 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(688272007123/10000000000000 : ℚ),(172068001781/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(927233963023/5000000000000 : ℚ),(1854467926047/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(416502911163/10000000000000 : ℚ),(104125727791/2500000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(35474773/976562500 : ℚ),(363261675521/10000000000000 : ℚ)⟩, ⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(6861532971759/10000000000000 : ℚ),(85769162147/125000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-9169912282283/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (7765135560919/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-167263475919971/8490000000000000 : ℚ), (-258258197080981/2340000000000000 : ℚ), (-45560123321717/60625000000000 : ℚ)]
          pairSlope := ![(487877542979/2653125000000 : ℚ), (284083017649013/585000000000000 : ℚ), (12484171534017/7578125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (53/172 : ℚ), (79/128 : ℚ)]
          pairUpper := ![(1481/5056 : ℚ), (19/44 : ℚ), (167/192 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(654993734447/10000000000000 : ℚ),(40937108403/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(441200884143/2500000000000 : ℚ),(1764803536573/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(196347518431/5000000000000 : ℚ),(392695036863/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(34163077127/1000000000000 : ℚ),(341630771271/10000000000000 : ℚ)⟩, ⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(6813839769481/10000000000000 : ℚ),(3406919884741/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-37584151226591/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (26989775864397/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16102034110257/268000000000000 : ℚ), (-74159869410271/405000000000000 : ℚ), (-1441048799611383/1745000000000000 : ℚ)]
          pairSlope := ![(14662758858211/41875000000000 : ℚ), (34121638833973/50625000000000 : ℚ), (11900078975991/6816406250000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (263/688 : ℚ), (337/512 : ℚ)]
          pairUpper := ![(955/2528 : ℚ), (1/2 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(221083242509/2000000000000 : ℚ),(552708106273/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2499053320777/10000000000000 : ℚ),(1249526660389/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(74540403217/1000000000000 : ℚ),(745404032171/10000000000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(360978237107/5000000000000 : ℚ),(144391294843/2000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-2971470181951/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (52781984970671/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-117051976752629/2010000000000000 : ℚ), (-73285107738047/405000000000000 : ℚ), (-292892878346939/349000000000000 : ℚ)]
          pairSlope := ![(1319792099927/3925781250000 : ℚ), (33372179483771/50625000000000 : ℚ), (2393952025869/1363281250000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (263/688 : ℚ), (337/512 : ℚ)]
          pairUpper := ![(955/2528 : ℚ), (1/2 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212247870139/2000000000000 : ℚ),(132654918837/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(239918113503/1000000000000 : ℚ),(2399181135031/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(88801462057/1250000000000 : ℚ),(710411696457/10000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(68765773181/1000000000000 : ℚ),(687657731811/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-36349656294739/40000000000000 : ℚ), (-17/10 : ℚ), (-41310524221003/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (364023216906921/200000000000000 : ℚ), (27/10 : ℚ), (143225164826181/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15174590578073/287500000000000 : ℚ), (-2711230013015009/18872500000000000 : ℚ), (-1776921462073/1367187500000 : ℚ)]
          pairSlope := ![(11987126504981/35937500000000 : ℚ), (27449646097401/47181250000000 : ℚ), (3144108962073/1367187500000 : ℚ)]
          pairLower := ![(59/304 : ℚ), (29/85 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(233/608 : ℚ), (329/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(5345537690401/10000000000000 : ℚ),(2672768845201/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1215015418263/10000000000000 : ℚ),(151876927283/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(6741170683461/10000000000000 : ℚ),(3370585341731/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2652317867151/10000000000000 : ℚ),(165769866697/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23909569213/2000000000000 : ℚ),(59773923033/5000000000000 : ℚ)⟩, ⟨(109666375599/2000000000000 : ℚ),(137082969499/2500000000000 : ℚ)⟩, ⟨(1161570943447/2000000000000 : ℚ),(1451963679309/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(93806155133/1250000000000 : ℚ),(150089848213/2000000000000 : ℚ)⟩, ⟨(128227963461/1000000000000 : ℚ),(1282279634611/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-14794906708489/16000000000000 : ℚ), (-7/4 : ℚ), (-16359033270143/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (5863822278831/3200000000000 : ℚ), (11/4 : ℚ), (56117208928759/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-58744150381729/1150000000000000 : ℚ), (-2667645117411649/18872500000000000 : ℚ), (-3641065469087/2734375000000 : ℚ)]
          pairSlope := ![(11498240015527/35937500000000 : ℚ), (6683331716413/11795312500000 : ℚ), (6375440469087/2734375000000 : ℚ)]
          pairLower := ![(59/304 : ℚ), (29/85 : ℚ), (157/192 : ℚ)]
          pairUpper := ![(233/608 : ℚ), (329/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(528389525303/1000000000000 : ℚ),(5283895253031/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1168502376437/10000000000000 : ℚ),(584251188219/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(3331717203881/5000000000000 : ℚ),(6663434407763/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1275391112017/5000000000000 : ℚ),(510156444807/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(11013888539/1000000000000 : ℚ),(110138885391/10000000000000 : ℚ)⟩, ⟨(103925576943/2000000000000 : ℚ),(129906971179/2500000000000 : ℚ)⟩, ⟨(5749706353941/10000000000000 : ℚ),(2874853176971/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(715309412523/10000000000000 : ℚ),(178827353131/2500000000000 : ℚ)⟩, ⟨(246884544139/2000000000000 : ℚ),(154302840087/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-58000542163953/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (35468162786223/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-232673973487147/2150000000000000 : ℚ), (-142727474131917/650000000000000 : ℚ), (-6547029984127/4882812500000 : ℚ)]
          pairSlope := ![(16832839217743/33593750000000 : ℚ), (15326345697861/20312500000000 : ℚ), (11429842484127/4882812500000 : ℚ)]
          pairLower := ![(341/1216 : ℚ), (7/17 : ℚ), (643/768 : ℚ)]
          pairUpper := ![(139/304 : ℚ), (17/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(852949149469/5000000000000 : ℚ),(1705898298939/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410511143359/1250000000000 : ℚ),(3284089146873/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(322935783841/10000000000000 : ℚ),(161467891921/5000000000000 : ℚ)⟩, ⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(619005250529/1000000000000 : ℚ),(6190052505291/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(604437345019/5000000000000 : ℚ),(1208874690039/10000000000000 : ℚ)⟩, ⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-23113093797049/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (69922110488571/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-113957616305961/1075000000000000 : ℚ), (-141513341332763/650000000000000 : ℚ), (-671124439759/488281250000 : ℚ)]
          pairSlope := ![(16329409079793/33593750000000 : ℚ), (7519583745217/10156250000000 : ℚ), (1159405689759/488281250000 : ℚ)]
          pairLower := ![(341/1216 : ℚ), (7/17 : ℚ), (643/768 : ℚ)]
          pairUpper := ![(139/304 : ℚ), (17/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103183454451/625000000000 : ℚ),(1650935271217/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79456943737/250000000000 : ℚ),(3178277749481/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(151522530793/5000000000000 : ℚ),(303045061587/10000000000000 : ℚ)⟩, ⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(6135314367469/10000000000000 : ℚ),(613531436747/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1162487644733/10000000000000 : ℚ),(581243822367/5000000000000 : ℚ)⟩, ⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-31083262166583/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (119739817487349/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2930206654957187/70470000000000000 : ℚ), (-263639399982599/2340000000000000 : ℚ), (-1132157828197261/970000000000000 : ℚ)]
            pairSlope := ![(956144857103/3440917968750 : ℚ), (11718752068969/23400000000000 : ℚ), (8109783930051/3789062500000 : ℚ)]
            pairLower := ![(61/320 : ℚ), (53/172 : ℚ), (207/256 : ℚ)]
            pairUpper := ![(3337/10112 : ℚ), (19/44 : ℚ), (359/384 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914213593133/10000000000000 : ℚ),(457106796567/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2217404027543/10000000000000 : ℚ),(277175503443/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56945002637/5000000000000 : ℚ),(4555600211/400000000000 : ℚ)⟩, ⟨(416502911163/10000000000000 : ℚ),(104125727791/2500000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(250594593949/5000000000000 : ℚ),(501189187899/10000000000000 : ℚ)⟩, ⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(260561788787/312500000000 : ℚ),(1667595448237/2000000000000 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-12244353296809/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (46668909714581/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-117535749882989/2936250000000000 : ℚ), (-258258197080981/2340000000000000 : ℚ), (-1157508336101759/970000000000000 : ℚ)]
            pairSlope := ![(2431427835107/9175781250000 : ℚ), (284083017649013/585000000000000 : ℚ), (410217478881/189453125000 : ℚ)]
            pairLower := ![(61/320 : ℚ), (53/172 : ℚ), (207/256 : ℚ)]
            pairUpper := ![(3337/10112 : ℚ), (19/44 : ℚ), (359/384 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109324583007/1250000000000 : ℚ),(874596664057/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(424262815587/2000000000000 : ℚ),(132582129871/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(20966435459/2000000000000 : ℚ),(6552011081/625000000000 : ℚ)⟩, ⟨(196347518431/5000000000000 : ℚ),(392695036863/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(474162987691/10000000000000 : ℚ),(118540746923/2500000000000 : ℚ)⟩, ⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(1038744840389/1250000000000 : ℚ),(8309958723113/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-36987858568521/200000000000000 : ℚ)]
            slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (133596829872081/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-119516332525459/2017500000000000 : ℚ), (-263639399982599/2340000000000000 : ℚ), (-1421480557977/957031250000 : ℚ)]
            pairSlope := ![(4329981746159/12609375000000 : ℚ), (11718752068969/23400000000000 : ℚ), (2378511807977/957031250000 : ℚ)]
            pairLower := ![(143/640 : ℚ), (53/172 : ℚ), (463/512 : ℚ)]
            pairUpper := ![(29/79 : ℚ), (19/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108787819319/1000000000000 : ℚ),(1087878193191/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2474015368001/10000000000000 : ℚ),(1237007684001/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(87436220321/5000000000000 : ℚ),(174872440643/10000000000000 : ℚ)⟩, ⟨(416502911163/10000000000000 : ℚ),(104125727791/2500000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(668161500331/10000000000000 : ℚ),(167040375083/2500000000000 : ℚ)⟩, ⟨(258971817497/2500000000000 : ℚ),(1035887269989/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-14617301364257/80000000000000 : ℚ)]
            slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (10447538096039/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2083997609675207/36315000000000000 : ℚ), (-258258197080981/2340000000000000 : ℚ), (-1459719468777/957031250000 : ℚ)]
            pairSlope := ![(37387426306439/113484375000000 : ℚ), (284083017649013/585000000000000 : ℚ), (2416750718777/957031250000 : ℚ)]
            pairLower := ![(143/640 : ℚ), (53/172 : ℚ), (463/512 : ℚ)]
            pairUpper := ![(29/79 : ℚ), (19/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261023238647/2500000000000 : ℚ),(1044092954589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(593610119093/2500000000000 : ℚ),(2374440476373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1622479337/100000000000 : ℚ),(162247933701/10000000000000 : ℚ)⟩, ⟨(196347518431/5000000000000 : ℚ),(392695036863/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(635506494541/10000000000000 : ℚ),(317753247271/5000000000000 : ℚ)⟩, ⟨(993293382843/10000000000000 : ℚ),(248323345711/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (27/32 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-51788693990101/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (165132573527169/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-72933298797091/710000000000000 : ℚ), (-45207373876293/235000000000000 : ℚ), (-37743369562569/28320312500000 : ℚ)]
            pairSlope := ![(42816748950391/88750000000000 : ℚ), (1017153012729/1468750000000 : ℚ), (66063682062569/28320312500000 : ℚ)]
            pairLower := ![(29/104 : ℚ), (181/456 : ℚ), (3627/4352 : ℚ)]
            pairUpper := ![(35/79 : ℚ), (1/2 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(76159844103/500000000000 : ℚ),(1523196882061/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3058010620873/10000000000000 : ℚ),(1529005310437/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(318042074971/10000000000000 : ℚ),(79510518743/2500000000000 : ℚ)⟩, ⟨(825138928801/10000000000000 : ℚ),(412569464401/5000000000000 : ℚ)⟩, ⟨(3056950527571/5000000000000 : ℚ),(6113901055143/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(555086388049/5000000000000 : ℚ),(1110172776099/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-20594437304641/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (64972192578447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-271178872131449/2698000000000000 : ℚ), (-44710179105553/235000000000000 : ℚ), (-38686082223821/28320312500000 : ℚ)]
            pairSlope := ![(788245280956107/1686250000000000 : ℚ), (19910784527193/29375000000000 : ℚ), (67006394723821/28320312500000 : ℚ)]
            pairLower := ![(29/104 : ℚ), (181/456 : ℚ), (3627/4352 : ℚ)]
            pairUpper := ![(35/79 : ℚ), (1/2 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367757809011/2500000000000 : ℚ),(294206247209/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1476640740419/5000000000000 : ℚ),(2953281480839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(298368390213/10000000000000 : ℚ),(149184195107/5000000000000 : ℚ)⟩, ⟨(157576975051/2000000000000 : ℚ),(98485609407/1250000000000 : ℚ)⟩, ⟨(3029223684593/5000000000000 : ℚ),(6058447369187/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(532945286127/5000000000000 : ℚ),(213178114451/2000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-47890725369433/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (157193905082067/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6541815457133321/65530000000000000 : ℚ), (-492333908370777/2810000000000000 : ℚ), (-64630764293/48828125000 : ℚ)]
            pairSlope := ![(121067114847679/255976562500000 : ℚ), (28685432491127/43906250000000 : ℚ), (113458889293/48828125000 : ℚ)]
            pairLower := ![(71/256 : ℚ), (263/688 : ℚ), (849/1024 : ℚ)]
            pairUpper := ![(281/644 : ℚ), (31/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(704275373079/5000000000000 : ℚ),(1408550746159/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145549912113/500000000000 : ℚ),(2910998242261/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(74540403217/1000000000000 : ℚ),(745404032171/10000000000000 : ℚ)⟩, ⟨(753617359343/1250000000000 : ℚ),(1205787774949/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(532703102567/5000000000000 : ℚ),(213081241027/2000000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-19016783466181/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (2470365099279/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3198622205881143/32765000000000000 : ℚ), (-486084823138323/2810000000000000 : ℚ), (-2318307839699/1708984375000 : ℚ)]
            pairSlope := ![(117234069279551/255976562500000 : ℚ), (5605618236357/8781250000000 : ℚ), (4027292214699/1708984375000 : ℚ)]
            pairLower := ![(71/256 : ℚ), (263/688 : ℚ), (849/1024 : ℚ)]
            pairUpper := ![(281/644 : ℚ), (31/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679170838077/5000000000000 : ℚ),(271668335231/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1403616533681/5000000000000 : ℚ),(2807233067363/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(88801462057/1250000000000 : ℚ),(710411696457/10000000000000 : ℚ)⟩, ⟨(59727077853/100000000000 : ℚ),(5972707785301/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(204426051437/2000000000000 : ℚ),(511065128593/5000000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/2 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-24837926693419/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (103969410677433/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-101459763081/4375000000000 : ℚ), (-346376861139393/2867500000000000 : ℚ), (-1574112947353/2500000000000 : ℚ)]
          pairSlope := ![(1467564389/6835937500 : ℚ), (187413379790511/358437500000000 : ℚ), (4205775692767/2812500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (13/41 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(81/256 : ℚ), (99/224 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(730527255687/10000000000000 : ℚ),(91315906961/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1925359456989/10000000000000 : ℚ),(192535945699/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(275730865841/2500000000000 : ℚ),(220584692673/2000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-9743627885989/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (40354385029123/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-10854594716403/490000000000000 : ℚ), (-42467243662983/358437500000000 : ℚ), (-318472886657/500000000000 : ℚ)]
          pairSlope := ![(389503844101/1914062500000 : ℚ), (9097870445027/17921875000000 : ℚ), (468032033959/312500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (13/41 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(81/256 : ℚ), (99/224 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(347986710213/5000000000000 : ℚ),(695973420427/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458572557149/2500000000000 : ℚ),(1834290228597/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1058801955491/10000000000000 : ℚ),(264700488873/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-7858554148447/40000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (27755950773573/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3729828253021/57500000000000 : ℚ), (-1050852810478181/5450000000000000 : ℚ), (-32407238828839/45000000000000 : ℚ)]
          pairSlope := ![(668485660211/1796875000000 : ℚ), (237094229087751/340625000000000 : ℚ), (170082112217/105468750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (16/41 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (57/112 : ℚ), (69/80 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1155669727711/10000000000000 : ℚ),(36114678991/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2569995441997/10000000000000 : ℚ),(1284997720999/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(268293141929/400000000000 : ℚ),(3353664274113/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-15545576853531/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (54325046048559/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-125965210837/2000000000000 : ℚ), (-1039441780506321/5450000000000000 : ℚ), (-9856960007977/13500000000000 : ℚ)]
          pairSlope := ![(5592031817/15625000000 : ℚ), (232104961848081/340625000000000 : ℚ), (4096767509263/2531250000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (16/41 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(51/128 : ℚ), (57/112 : ℚ), (69/80 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1110398346679/10000000000000 : ℚ),(27759958667/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1234660137467/5000000000000 : ℚ),(493864054987/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(6657904099727/10000000000000 : ℚ),(416119006233/625000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-20850951720831/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (93123731037879/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-214948954443/9812500000000 : ℚ), (-6870238883331/70000000000000 : ℚ), (-657046820989633/1055000000000000 : ℚ)]
          pairSlope := ![(2507121819019/12265625000000 : ℚ), (28151451151209/61250000000000 : ℚ), (12224858727507/8242187500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/24 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(799/2624 : ℚ), (7/17 : ℚ), (643/768 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122652657181/2000000000000 : ℚ),(306631642953/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862256768869/5000000000000 : ℚ),(1724513537739/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(80668495437/2000000000000 : ℚ),(201671238593/5000000000000 : ℚ)⟩, ⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(619005250529/1000000000000 : ℚ),(6190052505291/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-8153123468809/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (7205569349561/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-98414785695053/4710000000000000 : ℚ), (-6713026847997/70000000000000 : ℚ), (-664507184057297/1055000000000000 : ℚ)]
          pairSlope := ![(14235745729393/73593750000000 : ℚ), (680731811223/1531250000000 : ℚ), (3060146617011/2060546875000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/24 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(799/2624 : ℚ), (7/17 : ℚ), (643/768 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72795745257/1250000000000 : ℚ),(582365962057/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1637629397627/10000000000000 : ℚ),(409407349407/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(380060826693/10000000000000 : ℚ),(190030413347/5000000000000 : ℚ)⟩, ⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(6135314367469/10000000000000 : ℚ),(613531436747/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-34508216285839/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (127885471234227/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2165311139581/34687500000000 : ℚ), (-2169898960153819/13114000000000000 : ℚ), (-338890961946273/475000000000000 : ℚ)]
          pairSlope := ![(39116434129/108398437500 : ℚ), (129620341469787/204906250000000 : ℚ), (2971765769613/1855468750000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (247/672 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(509/1312 : ℚ), (41/85 : ℚ), (329/384 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1014947537817/10000000000000 : ℚ),(507473768909/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23682494673/100000000000 : ℚ),(2368249467301/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(775740842847/10000000000000 : ℚ),(24241901339/312500000000 : ℚ)⟩, ⟨(349160673379/2500000000000 : ℚ),(1396642693517/10000000000000 : ℚ)⟩, ⟨(6587712214501/10000000000000 : ℚ),(3293856107251/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-13619853536013/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (49940275795333/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-134436177973967/2220000000000000 : ℚ), (-5350762907339133/32785000000000000 : ℚ), (-687041833565381/950000000000000 : ℚ)]
          pairSlope := ![(24059306116751/69375000000000 : ℚ), (126537828322017/204906250000000 : ℚ), (5963780831151/3710937500000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (247/672 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(509/1312 : ℚ), (41/85 : ℚ), (329/384 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(486423340571/5000000000000 : ℚ),(972846681143/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2270012536151/10000000000000 : ℚ),(283751567019/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(147974148901/2000000000000 : ℚ),(369935372253/5000000000000 : ℚ)⟩, ⟨(1346646356093/10000000000000 : ℚ),(673323178047/5000000000000 : ℚ)⟩, ⟨(3268495238949/5000000000000 : ℚ),(6536990477899/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (13/16 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 0 (13/16 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-35479519116209/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (130140217341873/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3415646274884707/63570000000000000 : ℚ), (-346376861139393/2867500000000000 : ℚ), (-10938526195927/10000000000000 : ℚ)]
          pairSlope := ![(20335478776013/62080078125000 : ℚ), (187413379790511/358437500000000 : ℚ), (321468782059/156250000000 : ℚ)]
          pairLower := ![(263/1264 : ℚ), (13/41 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(187/512 : ℚ), (99/224 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(521757634061/5000000000000 : ℚ),(1043515268123/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2410004024849/10000000000000 : ℚ),(48200080497/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3606645273/250000000000 : ℚ),(144265810921/10000000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(329544029207/5000000000000 : ℚ),(131817611683/2000000000000 : ℚ)⟩, ⟨(275730865841/2500000000000 : ℚ),(220584692673/2000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-14010411639711/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (10169380477751/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1101370232093281/21190000000000000 : ℚ), (-42467243662983/358437500000000 : ℚ), (-50266934560553/45000000000000 : ℚ)]
          pairSlope := ![(12991364903079/41386718750000 : ℚ), (9097870445027/17921875000000 : ℚ), (45681615299/21972656250 : ℚ)]
          pairLower := ![(263/1264 : ℚ), (13/41 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(187/512 : ℚ), (99/224 : ℚ), (59/64 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1000743688549/10000000000000 : ℚ),(20014873771/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(577805708963/2500000000000 : ℚ),(2311222835853/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16671852833/1250000000000 : ℚ),(26674964533/2000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(626717793667/10000000000000 : ℚ),(156679448417/2500000000000 : ℚ)⟩, ⟨(1058801955491/10000000000000 : ℚ),(264700488873/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-51531400376859/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (164615547697029/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3268631477109241/30030000000000000 : ℚ), (-1050852810478181/5450000000000000 : ℚ), (-155721373096649/135000000000000 : ℚ)]
          pairSlope := ![(58136562594059/117304687500000 : ℚ), (237094229087751/340625000000000 : ℚ), (896318088719/421875000000 : ℚ)]
          pairLower := ![(1481/5056 : ℚ), (16/41 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(113/256 : ℚ), (57/112 : ℚ), (149/160 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1515629422847/10000000000000 : ℚ),(5920427433/39062500000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3048436068463/10000000000000 : ℚ),(190527254279/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(35474773/976562500 : ℚ),(363261675521/10000000000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1099167531141/10000000000000 : ℚ),(549583765571/5000000000000 : ℚ)⟩, ⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(8250475358637/10000000000000 : ℚ),(4125237679319/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-20490231263821/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (12952558569027/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3200849974958203/30030000000000000 : ℚ), (-1039441780506321/5450000000000000 : ℚ), (-119380251177571/101250000000000 : ℚ)]
          pairSlope := ![(28183204532893/58652343750000 : ℚ), (232104961848081/340625000000000 : ℚ), (169982667811/79101562500 : ℚ)]
          pairLower := ![(1481/5056 : ℚ), (16/41 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(113/256 : ℚ), (57/112 : ℚ), (149/160 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(731793973707/5000000000000 : ℚ),(292717589483/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1471881655571/5000000000000 : ℚ),(2943763311143/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(34163077127/1000000000000 : ℚ),(341630771271/10000000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(263782405051/2500000000000 : ℚ),(211025924041/2000000000000 : ℚ)⟩, ⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(8221144578087/10000000000000 : ℚ),(1027643072261/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-43945098179617/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (148910292995517/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1346977447271949/16630000000000000 : ℚ), (-346376861139393/2867500000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(54434461764911/129921875000000 : ℚ), (187413379790511/358437500000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(631/2528 : ℚ), (13/41 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(53/128 : ℚ), (99/224 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(646251443817/5000000000000 : ℚ),(258500577527/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(551519603687/2000000000000 : ℚ),(689399504609/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14738768563/625000000000 : ℚ),(235820297009/10000000000000 : ℚ)⟩, ⟨(449915171411/10000000000000 : ℚ),(112478792853/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(275730865841/2500000000000 : ℚ),(220584692673/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-17422263822639/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (11682308293667/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1312493257139111/16630000000000000 : ℚ), (-42467243662983/358437500000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(26266107889729/64960937500000 : ℚ), (9097870445027/17921875000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(631/2528 : ℚ), (13/41 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(53/128 : ℚ), (99/224 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1244447415901/10000000000000 : ℚ),(622223707951/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1327535033371/5000000000000 : ℚ),(2655070066743/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(110005348399/5000000000000 : ℚ),(220010696799/10000000000000 : ℚ)⟩, ⟨(424804015071/10000000000000 : ℚ),(13275125471/312500000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1058801955491/10000000000000 : ℚ),(264700488873/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-12176215221691/40000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (182836361135133/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1129355797476509/7805000000000000 : ℚ), (-1050852810478181/5450000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
          pairSlope := ![(71994116111419/121953125000000 : ℚ), (237094229087751/340625000000000 : ℚ), (2422875218217/976562500000 : ℚ)]
          pairLower := ![(3337/10112 : ℚ), (16/41 : ℚ), (231/256 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (57/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1790619885541/10000000000000 : ℚ),(895309942771/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3385858539539/10000000000000 : ℚ),(169292926977/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(250594593949/5000000000000 : ℚ),(501189187899/10000000000000 : ℚ)⟩, ⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(322851972983/2000000000000 : ℚ),(403564966229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-24282766768789/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (72153635796891/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-555825939070727/3902500000000000 : ℚ), (-1039441780506321/5450000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
          pairSlope := ![(1753927945951/3048828125000 : ℚ), (232104961848081/340625000000000 : ℚ), (2461706541717/976562500000 : ℚ)]
          pairLower := ![(3337/10112 : ℚ), (16/41 : ℚ), (231/256 : ℚ)]
          pairUpper := ![(31/64 : ℚ), (57/112 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(867241670313/5000000000000 : ℚ),(1734483340627/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81992767951/250000000000 : ℚ),(3279710718041/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(474162987691/10000000000000 : ℚ),(118540746923/2500000000000 : ℚ)⟩, ⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(1560652781597/10000000000000 : ℚ),(780326390799/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-29528090945631/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (23186402673201/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-183935708467547/3875000000000000 : ℚ), (-6870238883331/70000000000000 : ℚ), (-2296824394950947/2110000000000000 : ℚ)]
          pairSlope := ![(4576694419437/15136718750000 : ℚ), (28151451151209/61250000000000 : ℚ), (1056340943229/515136718750 : ℚ)]
          pairLower := ![(131/656 : ℚ), (7/24 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(1823/5248 : ℚ), (7/17 : ℚ), (1411/1536 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173694652621/2000000000000 : ℚ),(434236631553/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2146889136407/10000000000000 : ℚ),(268361142051/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(129119588101/10000000000000 : ℚ),(64559794051/5000000000000 : ℚ)⟩, ⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(575626360729/10000000000000 : ℚ),(57562636073/1000000000000 : ℚ)⟩, ⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(3975911044483/5000000000000 : ℚ),(7951822088967/10000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-11620687706821/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (45141879895409/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-355023088566461/7750000000000000 : ℚ), (-6713026847997/70000000000000 : ℚ), (-1172645821781587/1055000000000000 : ℚ)]
          pairSlope := ![(8750577132181/30273437500000 : ℚ), (680731811223/1531250000000 : ℚ), (17077336143/8242187500 : ℚ)]
          pairLower := ![(131/656 : ℚ), (7/24 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(1823/5248 : ℚ), (7/17 : ℚ), (1411/1536 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(415024560957/5000000000000 : ℚ),(166009824383/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2051903631609/10000000000000 : ℚ),(205190363161/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(29781770557/2500000000000 : ℚ),(119127082229/10000000000000 : ℚ)⟩, ⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(54598450331/1000000000000 : ℚ),(545984503311/10000000000000 : ℚ)⟩, ⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(1583628978893/2000000000000 : ℚ),(3959072447233/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-36403046964423/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (132262948893141/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-140086725395629/2010000000000000 : ℚ), (-6870238883331/70000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(23903671587421/62812500000000 : ℚ), (28151451151209/61250000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(311/1312 : ℚ), (7/24 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(16/41 : ℚ), (7/17 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1070677851893/10000000000000 : ℚ),(535338925947/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2449313868391/10000000000000 : ℚ),(306164233549/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(205131188261/10000000000000 : ℚ),(102565594131/5000000000000 : ℚ)⟩, ⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(394073784221/5000000000000 : ℚ),(788147568443/10000000000000 : ℚ)⟩, ⟨(455535916777/5000000000000 : ℚ),(182214366711/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-2876388668179/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (51700868804937/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-136115184254969/2010000000000000 : ℚ), (-6713026847997/70000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(2875325668309/7851562500000 : ℚ), (680731811223/1531250000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(311/1312 : ℚ), (7/24 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(16/41 : ℚ), (7/17 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(205456333441/2000000000000 : ℚ),(513640833603/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2350039491133/10000000000000 : ℚ),(1175019745567/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(95442768371/5000000000000 : ℚ),(190885536743/10000000000000 : ℚ)⟩, ⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(375962345767/5000000000000 : ℚ),(150384938307/2000000000000 : ℚ)⟩, ⟨(217883872217/2500000000000 : ℚ),(871535488869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-50383542297393/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (32459440150593/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-42225071446518559/368185000000000000 : ℚ), (-20123897102919287/116930000000000000 : ℚ), (-2485353907519/1953125000000 : ℚ)]
          pairSlope := ![(595959414692341/1150578125000000 : ℚ), (236178461131719/365406250000000 : ℚ), (4438478907519/1953125000000 : ℚ)]
          pairLower := ![(2979/10304 : ℚ), (503/1328 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(19/41 : ℚ), (41/85 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(740934445549/5000000000000 : ℚ),(1481868891099/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3005503717647/10000000000000 : ℚ),(187843982353/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(70130116331/2000000000000 : ℚ),(43831322707/1250000000000 : ℚ)⟩, ⟨(3635538611/50000000000 : ℚ),(727107722201/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(349160673379/2500000000000 : ℚ),(1396642693517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-4005091458527/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (63824081847207/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16560852179728169/147274000000000000 : ℚ), (-9931080643372861/58465000000000000 : ℚ), (-318181638361/244140625000 : ℚ)]
          pairSlope := ![(14466719631357/28764453125000 : ℚ), (461390587793749/730812500000000 : ℚ), (562322263361/244140625000 : ℚ)]
          pairLower := ![(2979/10304 : ℚ), (503/1328 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(19/41 : ℚ), (41/85 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286077961323/2000000000000 : ℚ),(178798725827/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1450547314709/5000000000000 : ℚ),(2901094629419/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(164777458707/5000000000000 : ℚ),(65910983483/2000000000000 : ℚ)⟩, ⟨(27706217799/400000000000 : ℚ),(43290965311/625000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(1346646356093/10000000000000 : ℚ),(673323178047/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-43170099390223/200000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (147251363224959/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2817783850496703/28894000000000000 : ℚ), (-2068924430806963/12990000000000000 : ℚ), (-6084004752922997/5310000000000000 : ℚ)]
            pairSlope := ![(1039125980884371/2257343750000000 : ℚ), (5207269822573/8457031250000 : ℚ), (10967442297367/5185546875000 : ℚ)]
            pairLower := ![(749/2624 : ℚ), (247/672 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(2221/5312 : ℚ), (107/228 : ℚ), (4033/4352 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1269708805593/10000000000000 : ℚ),(634854402797/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1363438548379/5000000000000 : ℚ),(2726877096759/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(338765023931/10000000000000 : ℚ),(84691255983/2500000000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(189895347529/2000000000000 : ℚ),(474738368823/5000000000000 : ℚ)⟩, ⟨(129691679043/1000000000000 : ℚ),(1296916790431/10000000000000 : ℚ)⟩, ⟨(2035523937671/2500000000000 : ℚ),(1628419150137/2000000000000 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-17109373043417/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (57741780764503/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13766976275326899/144470000000000000 : ℚ), (-2039102233913413/12990000000000000 : ℚ), (-518171762810527/442500000000000 : ℚ)]
            pairSlope := ![(1005224727277583/2257343750000000 : ℚ), (81266336480161/135312500000000 : ℚ), (7394268753211/3457031250000 : ℚ)]
            pairLower := ![(749/2624 : ℚ), (247/672 : ℚ), (103/128 : ℚ)]
            pairUpper := ![(2221/5312 : ℚ), (107/228 : ℚ), (4033/4352 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38190564829/312500000000 : ℚ),(1222098074529/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1312313199193/5000000000000 : ℚ),(2624626398387/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(318181162503/10000000000000 : ℚ),(39772645313/1250000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(7271748341/80000000000 : ℚ),(454484271313/5000000000000 : ℚ)⟩, ⟨(78048502853/625000000000 : ℚ),(1248776045649/10000000000000 : ℚ)⟩, ⟨(8111163806009/10000000000000 : ℚ),(811116380601/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-10121092525503/40000000000000 : ℚ)]
            slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (162746929764261/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2110299118309201/16742000000000000 : ℚ), (-2068924430806963/12990000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
            pairSlope := ![(2465659105000143/4577890625000000 : ℚ), (5207269822573/8457031250000 : ℚ), (2422875218217/976562500000 : ℚ)]
            pairLower := ![(1673/5248 : ℚ), (247/672 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(301/664 : ℚ), (107/228 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1488395959631/10000000000000 : ℚ),(93024747477/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3013832032671/10000000000000 : ℚ),(94182251021/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(456515691051/10000000000000 : ℚ),(114128922763/2500000000000 : ℚ)⟩, ⟨(335239157767/5000000000000 : ℚ),(134095663107/2000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(147633779079/1250000000000 : ℚ),(1181070232633/10000000000000 : ℚ)⟩, ⟨(129691679043/1000000000000 : ℚ),(1296916790431/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-20115298886869/80000000000000 : ℚ)]
            slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (2560245954277/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5179110758767139/41855000000000000 : ℚ), (-2039102233913413/12990000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
            pairSlope := ![(21393579312211/40874023437500 : ℚ), (81266336480161/135312500000000 : ℚ), (2461706541717/976562500000 : ℚ)]
            pairLower := ![(1673/5248 : ℚ), (247/672 : ℚ), (231/256 : ℚ)]
            pairUpper := ![(301/664 : ℚ), (107/228 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(718403531673/5000000000000 : ℚ),(1436807063347/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2909370402587/10000000000000 : ℚ),(727342600647/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(431152407149/10000000000000 : ℚ),(8623048143/200000000000 : ℚ)⟩, ⟨(637750959331/10000000000000 : ℚ),(159437739833/2500000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1135260806493/10000000000000 : ℚ),(567630403247/5000000000000 : ℚ)⟩, ⟨(78048502853/625000000000 : ℚ),(1248776045649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (13/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (13/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-12673284642591/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (187500989327589/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-20122416997/156250000000 : ℚ), (-21361615196010797/67510000000000000 : ℚ), (-1809339081944887/1895000000000000 : ℚ)]
          pairSlope := ![(215055399749/390625000000 : ℚ), (99740082000581/105484375000000 : ℚ), (703779166557/370117187500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (41/85 : ℚ), (137/192 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (419/704 : ℚ), (583/640 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1863718329791/10000000000000 : ℚ),(29120598903/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3472240543103/10000000000000 : ℚ),(27126879243/78125000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(349160673379/2500000000000 : ℚ),(1396642693517/10000000000000 : ℚ)⟩, ⟨(4020057026613/10000000000000 : ℚ),(2010028513307/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(1231690769221/5000000000000 : ℚ),(2463381538443/10000000000000 : ℚ)⟩, ⟨(7773545914917/10000000000000 : ℚ),(3886772957459/5000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-25292795688367/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (2961972346421/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-158129567833/1250000000000 : ℚ), (-10660583063674399/33755000000000000 : ℚ), (-3686781786853439/3790000000000000 : ℚ)]
          pairSlope := ![(836601616357/1562500000000 : ℚ), (49257849324959/52742187500000 : ℚ), (5676883861509/2960937500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (41/85 : ℚ), (137/192 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (419/704 : ℚ), (583/640 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1806628263453/10000000000000 : ℚ),(903314131727/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3365877666387/10000000000000 : ℚ),(841469416597/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1346646356093/10000000000000 : ℚ),(673323178047/5000000000000 : ℚ)⟩, ⟨(1976392445019/5000000000000 : ℚ),(3952784890039/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(2400290191921/10000000000000 : ℚ),(1200145095961/5000000000000 : ℚ)⟩, ⟨(1934343532761/2500000000000 : ℚ),(1547474826209/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-87363193209243/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (229518433448613/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-101437108891593/445000000000000 : ℚ), (-1731752513736207/3970000000000000 : ℚ), (-3462470750394343/3310000000000000 : ℚ)]
          pairSlope := ![(2162005997707/2781250000000 : ℚ), (229090750876669/198500000000000 : ℚ), (10378671816543/5171875000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (47/85 : ℚ), (289/384 : ℚ)]
          pairUpper := ![(21/38 : ℚ), (29/44 : ℚ), (37/40 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2569505682623/10000000000000 : ℚ),(40148526291/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4250341360159/10000000000000 : ℚ),(26564633501/62500000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(126215628531/625000000000 : ℚ),(2019450056497/10000000000000 : ℚ)⟩, ⟨(4642264374341/10000000000000 : ℚ),(2321132187171/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(403279717849/2000000000000 : ℚ),(1008199294623/5000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩, ⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-1403165500073/3200000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (91183819636173/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20132185238751/89000000000000 : ℚ), (-1738648044969381/3970000000000000 : ℚ), (-3533258894772077/3310000000000000 : ℚ)]
          pairSlope := ![(10617887276569/13906250000000 : ℚ), (7112439806329/6203125000000 : ℚ), (10480622842437/5171875000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (47/85 : ℚ), (289/384 : ℚ)]
          pairUpper := ![(21/38 : ℚ), (29/44 : ℚ), (37/40 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25056526787/100000000000 : ℚ),(2505652678701/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4144719074371/10000000000000 : ℚ),(1036179768593/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(980250489731/5000000000000 : ℚ),(1960500979463/10000000000000 : ℚ)⟩, ⟨(4576760647537/10000000000000 : ℚ),(2288380323769/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1957483769657/10000000000000 : ℚ),(978741884829/5000000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩, ⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-78402988818029/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (42880275574173/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-47223452640391/250000000000000 : ℚ), (-21361615196010797/67510000000000000 : ℚ), (-2969994178247/2148437500000 : ℚ)]
          pairSlope := ![(5443470126623/7812500000000 : ℚ), (99740082000581/105484375000000 : ℚ), (5118431678247/2148437500000 : ℚ)]
          pairLower := ![(223/608 : ℚ), (41/85 : ℚ), (329/384 : ℚ)]
          pairUpper := ![(17/32 : ℚ), (419/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288246282419/1250000000000 : ℚ),(2305970259353/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3970395886497/10000000000000 : ℚ),(1985197943249/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(666627869619/10000000000000 : ℚ),(33331393481/500000000000 : ℚ)⟩, ⟨(349160673379/2500000000000 : ℚ),(1396642693517/10000000000000 : ℚ)⟩, ⟨(6587712214501/10000000000000 : ℚ),(3293856107251/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(1231690769221/5000000000000 : ℚ),(2463381538443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-31418303593667/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (85007547645581/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-46710543805437/250000000000000 : ℚ), (-10660583063674399/33755000000000000 : ℚ), (-6092153566303/4296875000000 : ℚ)]
          pairSlope := ![(1332578732459/1953125000000 : ℚ), (49257849324959/52742187500000 : ℚ), (10389028566303/4296875000000 : ℚ)]
          pairLower := ![(223/608 : ℚ), (41/85 : ℚ), (329/384 : ℚ)]
          pairUpper := ![(17/32 : ℚ), (419/704 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2244164542403/10000000000000 : ℚ),(561041135601/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(772795887687/2000000000000 : ℚ),(965994859609/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(317010417947/5000000000000 : ℚ),(126804167179/2000000000000 : ℚ)⟩, ⟨(1346646356093/10000000000000 : ℚ),(673323178047/5000000000000 : ℚ)⟩, ⟨(3268495238949/5000000000000 : ℚ),(6536990477899/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(2400290191921/10000000000000 : ℚ),(1200145095961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-103337804471179/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (255115543601943/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-975226011368071/3350000000000000 : ℚ), (-207998346002101/468125000000000 : ℚ), (-201948663007/139160156250 : ℚ)]
            pairSlope := ![(47256588235539/52343750000000 : ℚ), (273014771021311/234062500000000 : ℚ), (341108819257/139160156250 : ℚ)]
            pairLower := ![(29/64 : ℚ), (97/173 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(22/37 : ℚ), (29/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3039347190327/10000000000000 : ℚ),(379918398791/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2362180959277/5000000000000 : ℚ),(944872383711/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2096810603087/10000000000000 : ℚ),(131050662693/625000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1228475748891/5000000000000 : ℚ),(2456951497783/10000000000000 : ℚ)⟩, ⟨(3244534285783/10000000000000 : ℚ),(405566785723/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-41622695947669/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (101668800241657/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-194408381898511/670000000000000 : ℚ), (-668455127973917/1498000000000000 : ℚ), (-82918624753/55664062500 : ℚ)]
            pairSlope := ![(372943478797/418750000000 : ℚ), (542631922221213/468125000000000 : ℚ), (138582687253/55664062500 : ℚ)]
            pairLower := ![(29/64 : ℚ), (97/173 : ℚ), (455/512 : ℚ)]
            pairUpper := ![(22/37 : ℚ), (29/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1486524855273/5000000000000 : ℚ),(2973049710547/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4621309101893/10000000000000 : ℚ),(2310654550947/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1018510451661/5000000000000 : ℚ),(2037020903323/10000000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1196954482333/5000000000000 : ℚ),(2393908964667/10000000000000 : ℚ)⟩, ⟨(1588801489203/5000000000000 : ℚ),(3177602978407/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-20460685848653/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (253504716477561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-84006926476967341/277630000000000000 : ℚ), (-770059743156241/1795000000000000 : ℚ), (-5285806103449/3710937500000 : ℚ)]
            pairSlope := ![(401618760936487/433796875000000 : ℚ), (163858446647291/143600000000000 : ℚ), (8996743603449/3710937500000 : ℚ)]
            pairLower := ![(4543/9920 : ℚ), (47/85 : ℚ), (673/768 : ℚ)]
            pairUpper := ![(23/38 : ℚ), (28/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1504462194753/5000000000000 : ℚ),(3008924389507/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4694531786621/10000000000000 : ℚ),(2347265893311/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(607035205293/5000000000000 : ℚ),(1214070410587/10000000000000 : ℚ)⟩, ⟨(126215628531/625000000000 : ℚ),(2019450056497/10000000000000 : ℚ)⟩, ⟨(1750271366379/2500000000000 : ℚ),(7001085465517/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(80556292111/312500000000 : ℚ),(2577801347553/10000000000000 : ℚ)⟩, ⟨(3140232865301/10000000000000 : ℚ),(1570116432651/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-8239678290751/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (101008033114021/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20948621135116691/69407500000000000 : ℚ), (-386434690785619/897500000000000 : ℚ), (-2712008736791/1855468750000 : ℚ)]
            pairSlope := ![(396489921765579/433796875000000 : ℚ), (813670137257123/718000000000000 : ℚ), (4567477486791/1855468750000 : ℚ)]
            pairLower := ![(4543/9920 : ℚ), (47/85 : ℚ), (673/768 : ℚ)]
            pairUpper := ![(23/38 : ℚ), (28/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588548449339/2000000000000 : ℚ),(367842780837/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(918254846491/2000000000000 : ℚ),(573909279057/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1167576721869/10000000000000 : ℚ),(116757672187/1000000000000 : ℚ)⟩, ⟨(980250489731/5000000000000 : ℚ),(1960500979463/10000000000000 : ℚ)⟩, ⟨(1391003001761/2000000000000 : ℚ),(3477507504403/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2513892245691/10000000000000 : ℚ),(628473061423/2500000000000 : ℚ)⟩, ⟨(614718564499/2000000000000 : ℚ),(96049775703/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/2 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 3 (1/2 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-56233628233909/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (173919799697949/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-239864989684571/1897500000000000 : ℚ), (-1167069719413757/4230000000000000 : ℚ), (-45787497907393/50000000000000 : ℚ)]
        pairSlope := ![(64390490898397/118593750000000 : ℚ), (229500413975767/264375000000000 : ℚ), (362105620557/195312500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (157/344 : ℚ), (179/256 : ℚ)]
        pairUpper := ![(2339/5056 : ℚ), (25/44 : ℚ), (173/192 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(413482560543/2500000000000 : ℚ),(1653930242173/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3220737031443/10000000000000 : ℚ),(805184257861/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(601438563241/5000000000000 : ℚ),(1202877126483/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(623839007613/5000000000000 : ℚ),(1247678015227/10000000000000 : ℚ)⟩, ⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩, ⟨(150952794271/200000000000 : ℚ),(7547639713551/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-179169180431/640000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (68533994226137/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-94209473348603/759000000000000 : ℚ), (-77462203965871/282000000000000 : ℚ), (-1445046349502099/1550000000000000 : ℚ)]
        pairSlope := ![(62594662561699/118593750000000 : ℚ), (37686182536541/44062500000000 : ℚ), (11310047857041/6054687500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (157/344 : ℚ), (179/256 : ℚ)]
        pairUpper := ![(2339/5056 : ℚ), (25/44 : ℚ), (173/192 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63988993011/400000000000 : ℚ),(399931206319/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3115181555733/10000000000000 : ℚ),(1557590777867/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(57830684317/500000000000 : ℚ),(1156613686341/10000000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩]
        upperPowers := ![⟨(120050419083/1000000000000 : ℚ),(1200504190831/10000000000000 : ℚ)⟩, ⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩, ⟨(3754208675877/5000000000000 : ℚ),(1501683470351/2000000000000 : ℚ)⟩] }
    )
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-81682491681681/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (220005068668983/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-803171215580653/3570000000000000 : ℚ), (-50557617226541/125000000000000 : ℚ), (-5670003845894131/5545000000000000 : ℚ)]
          pairSlope := ![(17181476368481/22312500000000 : ℚ), (34354615132167/31250000000000 : ℚ), (171375390864813/86640625000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (13/24 : ℚ), (1625/2176 : ℚ)]
          pairUpper := ![(173/316 : ℚ), (7/11 : ℚ), (11/12 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240242622593/1000000000000 : ℚ),(2402426225931/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2037083969157/5000000000000 : ℚ),(814833587663/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(2272977228953/5000000000000 : ℚ),(4545954457907/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(196593590891/1000000000000 : ℚ),(1965935908911/10000000000000 : ℚ)⟩, ⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-32757341816497/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (87295561798511/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8300064114011/37187500000000 : ℚ), (-6335816673911/15625000000000 : ℚ), (-11566940270652727/11090000000000000 : ℚ)]
          pairSlope := ![(7029607907583/9296875000000 : ℚ), (34081409840181/31250000000000 : ℚ), (21623134245063/10830078125000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (13/24 : ℚ), (1625/2176 : ℚ)]
          pairUpper := ![(173/316 : ℚ), (7/11 : ℚ), (11/12 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584952532437/2500000000000 : ℚ),(2339810129749/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15871920327/40000000000 : ℚ),(3967980081751/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(1120017511599/2500000000000 : ℚ),(4480070046397/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1907599967679/10000000000000 : ℚ),(5961249899/31250000000 : ℚ)⟩, ⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-78028038321747/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (213755218964469/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-61484657960901/275000000000000 : ℚ), (-49899831363959/130000000000000 : ℚ), (-7489493554749007/7465000000000000 : ℚ)]
          pairSlope := ![(85643427093091/111718750000000 : ℚ), (43222055234159/40625000000000 : ℚ), (57009484428459/29160156250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (365/688 : ℚ), (379/512 : ℚ)]
          pairUpper := ![(351/644 : ℚ), (5/8 : ℚ), (31/34 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2294942303579/10000000000000 : ℚ),(114747115179/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3958429980823/10000000000000 : ℚ),(494803747603/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1805934317429/10000000000000 : ℚ),(180593431743/1000000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1942394199977/10000000000000 : ℚ),(971197099989/5000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1558523994821/2000000000000 : ℚ),(3896309987053/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-31265274602937/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (84743830048251/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-346530940089/1562500000000 : ℚ), (-49978883003977/130000000000000 : ℚ), (-7636743006169173/7465000000000000 : ℚ)]
          pairSlope := ![(3822011801657/5078125000000 : ℚ), (5354648579923/5078125000000 : ℚ), (57525498439511/29160156250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (365/688 : ℚ), (379/512 : ℚ)]
          pairUpper := ![(351/644 : ℚ), (5/8 : ℚ), (31/34 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(139577118763/625000000000 : ℚ),(2233233900209/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96299806873/250000000000 : ℚ),(3851992274921/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(874796781309/5000000000000 : ℚ),(1749593562619/10000000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1884336389183/10000000000000 : ℚ),(29442756081/156250000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(7756711453693/10000000000000 : ℚ),(3878355726847/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-71800515597299/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (202848843892887/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1147751590889391/6310000000000000 : ℚ), (-354922401227741/1240000000000000 : ℚ), (-535506823914/389404296875 : ℚ)]
          pairSlope := ![(535086233550219/788750000000000 : ℚ), (54948008868687/62000000000000 : ℚ), (924911120789/389404296875 : ℚ)]
          pairLower := ![(19/52 : ℚ), (107/228 : ℚ), (1857/2176 : ℚ)]
          pairUpper := ![(41/79 : ℚ), (25/44 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2111779870507/10000000000000 : ℚ),(527944967627/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375646007209/1000000000000 : ℚ),(3756460072091/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(164955083303/2500000000000 : ℚ),(659820333213/10000000000000 : ℚ)⟩, ⟨(129691679043/1000000000000 : ℚ),(1296916790431/10000000000000 : ℚ)⟩, ⟨(6517981662911/10000000000000 : ℚ),(101843463483/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(850928894503/5000000000000 : ℚ),(1701857789007/10000000000000 : ℚ)⟩, ⟨(27166007103/125000000000 : ℚ),(2173280568241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-28725670528251/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (80296192311753/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-567200751827497/3155000000000000 : ℚ), (-17678884569291/62000000000000 : ℚ), (-8786811135017/6230468750000 : ℚ)]
          pairSlope := ![(523526401970481/788750000000000 : ℚ), (33855464368737/38750000000000 : ℚ), (15017279885017/6230468750000 : ℚ)]
          pairLower := ![(19/52 : ℚ), (107/228 : ℚ), (1857/2176 : ℚ)]
          pairUpper := ![(41/79 : ℚ), (25/44 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2051833609159/10000000000000 : ℚ),(51295840229/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3649826923261/10000000000000 : ℚ),(1824913461631/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(627427005651/10000000000000 : ℚ),(156856751413/2500000000000 : ℚ)⟩, ⟨(78048502853/625000000000 : ℚ),(1248776045649/10000000000000 : ℚ)⟩, ⟨(1293304475999/2000000000000 : ℚ),(1616630594999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1646952618057/10000000000000 : ℚ),(823476309029/5000000000000 : ℚ)⟩, ⟨(4126389337/19531250000 : ℚ),(422542268109/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-67600198651329/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (39058817099283/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-27385923044884247/153670000000000000 : ℚ), (-1443848472629177/5410000000000000 : ℚ), (-102800067021/75195312500 : ℚ)]
          pairSlope := ![(20078662379573/30013671875000 : ℚ), (3585510147947/4226562500000 : ℚ), (177995379521/75195312500 : ℚ)]
          pairLower := ![(233/640 : ℚ), (157/344 : ℚ), (435/512 : ℚ)]
          pairUpper := ![(661/1288 : ℚ), (71/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(994120568401/5000000000000 : ℚ),(1988241136803/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1808278569411/5000000000000 : ℚ),(3616557138823/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(326696935987/5000000000000 : ℚ),(26135754879/400000000000 : ℚ)⟩, ⟨(601438563241/5000000000000 : ℚ),(1202877126483/10000000000000 : ℚ)⟩, ⟨(6440092409579/10000000000000 : ℚ),(322004620479/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(825545690759/5000000000000 : ℚ),(1651091381519/10000000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-27015050083067/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (77219448937279/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2459666318433331/13970000000000000 : ℚ), (-1436527722018447/5410000000000000 : ℚ), (-1054133976503/751953125000 : ℚ)]
          pairSlope := ![(7140531177647/10914062500000 : ℚ), (17650676001621/21132812500000 : ℚ), (1806087101503/751953125000 : ℚ)]
          pairLower := ![(233/640 : ℚ), (157/344 : ℚ), (435/512 : ℚ)]
          pairUpper := ![(661/1288 : ℚ), (71/128 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1929646434503/10000000000000 : ℚ),(241205804313/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1754987475847/5000000000000 : ℚ),(701994990339/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(310601721671/5000000000000 : ℚ),(621203443343/10000000000000 : ℚ)⟩, ⟨(57830684317/500000000000 : ℚ),(1156613686341/10000000000000 : ℚ)⟩, ⟨(6387825796993/10000000000000 : ℚ),(3193912898497/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(199616025067/1250000000000 : ℚ),(1596928200537/10000000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-96092317893477/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (243702037083123/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-18145987955947/62500000000000 : ℚ), (-50557617226541/125000000000000 : ℚ), (-1526121305361/1076171875000 : ℚ)]
          pairSlope := ![(1324269182923219/1468750000000000 : ℚ), (34354615132167/31250000000000 : ℚ), (2602293180361/1076171875000 : ℚ)]
          pairLower := ![(47/104 : ℚ), (13/24 : ℚ), (3801/4352 : ℚ)]
          pairUpper := ![(47/79 : ℚ), (7/11 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706561160981/2500000000000 : ℚ),(113049785757/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1128250171681/2500000000000 : ℚ),(180520027469/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(585658168021/5000000000000 : ℚ),(1171316336043/10000000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(6938478611339/10000000000000 : ℚ),(346923930567/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2460770262939/10000000000000 : ℚ),(123038513147/500000000000 : ℚ)⟩, ⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-38652270093147/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (19397925798669/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-36172057149413/125000000000000 : ℚ), (-6335816673911/15625000000000 : ℚ), (-15659055301211/10761718750000 : ℚ)]
          pairSlope := ![(1306329995898863/1468750000000000 : ℚ), (34081409840181/31250000000000 : ℚ), (26420774051211/10761718750000 : ℚ)]
          pairLower := ![(47/104 : ℚ), (13/24 : ℚ), (3801/4352 : ℚ)]
          pairUpper := ![(47/79 : ℚ), (7/11 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2760876435223/10000000000000 : ℚ),(345109554403/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4408619499697/10000000000000 : ℚ),(2204309749849/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(140714042313/1250000000000 : ℚ),(225142467701/2000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(6891673641033/10000000000000 : ℚ),(3445836820517/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2397698702573/10000000000000 : ℚ),(1198849351287/5000000000000 : ℚ)⟩, ⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 1 (1/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-92075297121807/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (237236953139649/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-37956531760544857/134727500000000000 : ℚ), (-241196567026649/620000000000000 : ℚ), (-431487904498/301513671875 : ℚ)]
            pairSlope := ![(185892412607763/210511718750000 : ℚ), (83096933474103/77500000000000 : ℚ), (733001576373/301513671875 : ℚ)]
            pairLower := ![(577/1280 : ℚ), (373/696 : ℚ), (1801/2048 : ℚ)]
            pairUpper := ![(185/317 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2708096974169/10000000000000 : ℚ),(270809697417/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4393276909993/10000000000000 : ℚ),(2196638454997/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1163342990613/10000000000000 : ℚ),(581671495307/5000000000000 : ℚ)⟩, ⟨(1855961226273/10000000000000 : ℚ),(927980613137/5000000000000 : ℚ)⟩, ⟨(7067993694507/10000000000000 : ℚ),(1766998423627/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2336165783091/10000000000000 : ℚ),(584041445773/2500000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-7401436627429/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (94341991655857/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-75616237290860863/269455000000000000 : ℚ), (-120817115748693/310000000000000 : ℚ), (-7084902011/4824218750 : ℚ)]
            pairSlope := ![(73302480202081/84204687500000 : ℚ), (20593714055781/19375000000000 : ℚ), (11909120761/4824218750 : ℚ)]
            pairLower := ![(577/1280 : ℚ), (373/696 : ℚ), (1801/2048 : ℚ)]
            pairUpper := ![(185/317 : ℚ), (5/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33042127801/125000000000 : ℚ),(2643370224081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4288272347993/10000000000000 : ℚ),(2144136173997/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(279477003587/2500000000000 : ℚ),(1117908014349/10000000000000 : ℚ)⟩, ⟨(899484912027/5000000000000 : ℚ),(359793964811/2000000000000 : ℚ)⟩, ⟨(7022719809749/10000000000000 : ℚ),(28090879239/40000000000 : ℚ)⟩]
            upperPowers := ![⟨(2274098553813/10000000000000 : ℚ),(1137049276907/5000000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 3 (3/4 : ℚ)
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-87747141100501/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (9206120961351/8000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-259422707038407437/948550000000000000 : ℚ), (-16131160432954089/42530000000000000 : ℚ), (-103452497044601/78500000000000 : ℚ)]
              pairSlope := ![(12800368478273229/14821093750000000 : ℚ), (14026128228141189/13290625000000000 : ℚ), (5298652378969/2299804687500 : ℚ)]
              pairLower := ![(2353/5184 : ℚ), (365/688 : ℚ), (891/1024 : ℚ)]
              pairUpper := ![(731/1288 : ℚ), (215/347 : ℚ), (1035/1088 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(129039913383/500000000000 : ℚ),(2580798267661/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2131046518831/5000000000000 : ℚ),(4262093037663/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1185178385887/10000000000000 : ℚ),(37036824559/312500000000 : ℚ)⟩, ⟨(1805934317429/10000000000000 : ℚ),(180593431743/1000000000000 : ℚ)⟩, ⟨(6868468612837/10000000000000 : ℚ),(3434234306419/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(541681615839/2500000000000 : ℚ),(2166726463357/10000000000000 : ℚ)⟩, ⟨(1372980168169/5000000000000 : ℚ),(2745960336339/10000000000000 : ℚ)⟩, ⟨(8738581217179/10000000000000 : ℚ),(436929060859/500000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-35236166286899/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (91443357427059/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-258241806540952221/948550000000000000 : ℚ), (-16152887765266937/42530000000000000 : ℚ), (-1059990944288171/785000000000000 : ℚ)]
              pairSlope := ![(6304927151550951/7410546875000000 : ℚ), (1737222765487463/1661328125000000 : ℚ), (1342952901602/574951171875 : ℚ)]
              pairLower := ![(2353/5184 : ℚ), (365/688 : ℚ), (891/1024 : ℚ)]
              pairUpper := ![(731/1288 : ℚ), (215/347 : ℚ), (1035/1088 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2516869020491/10000000000000 : ℚ),(629217255123/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039129061671/2500000000000 : ℚ),(831303249337/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(22785657499/200000000000 : ℚ),(1139282874951/10000000000000 : ℚ)⟩, ⟨(874796781309/5000000000000 : ℚ),(1749593562619/10000000000000 : ℚ)⟩, ⟨(6820854812929/10000000000000 : ℚ),(682085481293/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(526555522493/2500000000000 : ℚ),(2106222089973/10000000000000 : ℚ)⟩, ⟨(1340508936121/5000000000000 : ℚ),(2681017872243/10000000000000 : ℚ)⟩, ⟨(8716788321073/10000000000000 : ℚ),(4358394160537/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-95262658890557/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (242375095334547/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-192979331464725199/625090000000000000 : ℚ), (-16131160432954089/42530000000000000 : ℚ), (-201737760499/129882812500 : ℚ)]
              pairSlope := ![(4546931332536621/4883515625000000 : ℚ), (14026128228141189/13290625000000000 : ℚ), (331620572999/129882812500 : ℚ)]
              pairLower := ![(1651/3456 : ℚ), (365/688 : ℚ), (1915/2048 : ℚ)]
              pairUpper := ![(95/161 : ℚ), (215/347 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21889397723/78125000000 : ℚ),(560368581709/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224421384569/500000000000 : ℚ),(4488427691381/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(272143529017/2000000000000 : ℚ),(680358822543/5000000000000 : ℚ)⟩, ⟨(1805934317429/10000000000000 : ℚ),(180593431743/1000000000000 : ℚ)⟩, ⟨(2085474283751/2500000000000 : ℚ),(1668379427001/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(601677647557/2500000000000 : ℚ),(2406710590229/10000000000000 : ℚ)⟩, ⟨(1372980168169/5000000000000 : ℚ),(2745960336339/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-38312394422971/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (96446037957643/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-192526552519370969/625090000000000000 : ℚ), (-16152887765266937/42530000000000000 : ℚ), (-207329625753/129882812500 : ℚ)]
              pairSlope := ![(1122271319071161/1220878906250000 : ℚ), (1737222765487463/1661328125000000 : ℚ), (337212438253/129882812500 : ℚ)]
              pairLower := ![(1651/3456 : ℚ), (365/688 : ℚ), (1915/2048 : ℚ)]
              pairUpper := ![(95/161 : ℚ), (215/347 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2736599601639/10000000000000 : ℚ),(68414990041/250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8562325813/19531250000 : ℚ),(4383910816257/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(655687173083/5000000000000 : ℚ),(1311374346167/10000000000000 : ℚ)⟩, ⟨(874796781309/5000000000000 : ℚ),(1749593562619/10000000000000 : ℚ)⟩, ⟨(4156968904367/5000000000000 : ℚ),(1662787561747/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1172030085009/5000000000000 : ℚ),(2344060170019/10000000000000 : ℚ)⟩, ⟨(1340508936121/5000000000000 : ℚ),(2681017872243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 0 (13/16 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (13/16 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-58147866539329/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (177624300387429/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-7168257575291/53750000000000 : ℚ), (-1481331110887499/5165000000000000 : ℚ), (-32688895702613/40000000000000 : ℚ)]
        pairSlope := ![(949352831753/1679687500000 : ℚ), (2242982879459/2521972656250 : ℚ), (1300472771383/750000000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (19/41 : ℚ), (21/32 : ℚ)]
        pairUpper := ![(123/256 : ℚ), (129/224 : ℚ), (141/160 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(855115684401/5000000000000 : ℚ),(1710231368803/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3289338896063/10000000000000 : ℚ),(51395920251/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(2253837332761/10000000000000 : ℚ),(1126918666381/5000000000000 : ℚ)⟩, ⟨(444270696131/625000000000 : ℚ),(7108331138097/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-23172890848839/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (14007434792263/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-5637388306241/43000000000000 : ℚ), (-2951726420553873/10330000000000000 : ℚ), (-99640284548363/120000000000000 : ℚ)]
        pairSlope := ![(462031567091/839843750000 : ℚ), (141535094188943/161406250000000 : ℚ), (3923463900349/2250000000000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (19/41 : ℚ), (21/32 : ℚ)]
        pairUpper := ![(123/256 : ℚ), (129/224 : ℚ), (141/160 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1655206489201/10000000000000 : ℚ),(827603244601/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(795876976833/2500000000000 : ℚ),(3183507907333/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(274062532099/1250000000000 : ℚ),(2192500256793/10000000000000 : ℚ)⟩, ⟨(7063543230669/10000000000000 : ℚ),(706354323067/1000000000000 : ℚ)⟩] }
    )
    (.split 0 (25/32 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-83355009261327/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (222830761411773/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5841641113349/25000000000000 : ℚ), (-913954646833039/2207500000000000 : ℚ), (-2302450638923/2500000000000 : ℚ)]
          pairSlope := ![(618299450203/781250000000 : ℚ), (61582341727557/55187500000000 : ℚ), (130733643023/70312500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (9/14 : ℚ), (9/10 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2451617919449/10000000000000 : ℚ),(49032358389/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4126495581699/10000000000000 : ℚ),(41264955817/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(3033256096507/10000000000000 : ℚ),(758314024127/2500000000000 : ℚ)⟩, ⟨(7524103751251/10000000000000 : ℚ),(1881025937813/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-33440625548439/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (88449958889897/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5799969884989/25000000000000 : ℚ), (-3666747530300473/8830000000000000 : ℚ), (-32819277677597/35000000000000 : ℚ)]
          pairSlope := ![(607653726683/781250000000 : ℚ), (152799110636571/137968750000000 : ℚ), (3688454717443/1968750000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (707/1296 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (9/14 : ℚ), (9/10 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2388616110601/10000000000000 : ℚ),(1194308055301/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4020452676813/10000000000000 : ℚ),(2010226338407/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩, ⟨(299382832017/400000000000 : ℚ),(3742285400213/5000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-76209550780627/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (210604918430349/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1556210508377/7250000000000 : ℚ), (-110568836216481/278750000000000 : ℚ), (-148195633936761/175000000000000 : ℚ)]
            pairSlope := ![(1687018086747/2265625000000 : ℚ), (484478310740359/446000000000000 : ℚ), (23978662722489/13671875000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (22/41 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(343/648 : ℚ), (107/169 : ℚ), (515/608 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2241457375899/10000000000000 : ℚ),(22414573759/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3900091082043/10000000000000 : ℚ),(975022770511/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1862193580053/10000000000000 : ℚ),(931096790027/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1794905582343/10000000000000 : ℚ),(224363197793/1250000000000 : ℚ)⟩, ⟨(1455499637559/5000000000000 : ℚ),(2910999275119/10000000000000 : ℚ)⟩, ⟨(6387631506869/10000000000000 : ℚ),(638763150687/1000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-30523287480613/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (16691686251669/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-678642092308847/3190000000000000 : ℚ), (-110811696592113/278750000000000 : ℚ), (-60251239354473/70000000000000 : ℚ)]
            pairSlope := ![(72810918215847/99687500000000 : ℚ), (2402294308947429/2230000000000000 : ℚ), (4823558440853/2734375000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (22/41 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(343/648 : ℚ), (107/169 : ℚ), (515/608 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1090117410021/5000000000000 : ℚ),(2180234820043/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3793565057197/10000000000000 : ℚ),(1896782528599/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1805122860617/10000000000000 : ℚ),(902561430309/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(869355824821/5000000000000 : ℚ),(1738711649643/10000000000000 : ℚ)⟩, ⟨(71130679853/250000000000 : ℚ),(2845227194121/10000000000000 : ℚ)⟩, ⟨(1583707762963/2500000000000 : ℚ),(6334831051853/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-84754212902371/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (225178597015821/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3212295285062227/12716875000000000 : ℚ), (-110568836216481/278750000000000 : ℚ), (-6152714826361171/5870000000000000 : ℚ)]
            pairSlope := ![(1309541951434653/1589609375000000 : ℚ), (484478310740359/446000000000000 : ℚ), (5732656923987/2866210937500 : ℚ)]
            pairLower := ![(4393/10112 : ℚ), (22/41 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(181/324 : ℚ), (107/169 : ℚ), (273/304 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498554193543/2000000000000 : ℚ),(623192741929/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4169974018811/10000000000000 : ℚ),(1042493504703/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(32903735543/312500000000 : ℚ),(1052919537377/10000000000000 : ℚ)⟩, ⟨(1862193580053/10000000000000 : ℚ),(931096790027/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2076159068111/10000000000000 : ℚ),(129759941757/625000000000 : ℚ)⟩, ⟨(1455499637559/5000000000000 : ℚ),(2910999275119/10000000000000 : ℚ)⟩, ⟨(3739818069171/5000000000000 : ℚ),(7479636138343/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-6802489197103/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (89409461945243/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-127728493538503011/508675000000000000 : ℚ), (-110811696592113/278750000000000 : ℚ), (-6277958105734581/5870000000000000 : ℚ)]
            pairSlope := ![(3220803237549753/3974023437500000 : ℚ), (2402294308947429/2230000000000000 : ℚ), (1157590271573/573242187500 : ℚ)]
            pairLower := ![(4393/10112 : ℚ), (22/41 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(181/324 : ℚ), (107/169 : ℚ), (273/304 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485892085507/2000000000000 : ℚ),(151841276721/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(508008306507/1250000000000 : ℚ),(4064066452057/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1009930275047/10000000000000 : ℚ),(126241284381/1250000000000 : ℚ)⟩, ⟨(1805122860617/10000000000000 : ℚ),(902561430309/5000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2016588577141/10000000000000 : ℚ),(1008294288571/5000000000000 : ℚ)⟩, ⟨(71130679853/250000000000 : ℚ),(2845227194121/10000000000000 : ℚ)⟩, ⟨(58121251177/78125000000 : ℚ),(7439520150657/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-52752423300377/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (167060770691607/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-67669065746489/521250000000000 : ℚ), (-8000174412344777/31270000000000000 : ℚ), (-342573686025891/422500000000000 : ℚ)]
        pairSlope := ![(9021878433983/16289062500000 : ℚ), (323610253408491/390875000000000 : ℚ), (11382517924707/6601562500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (149/336 : ℚ), (21/32 : ℚ)]
        pairUpper := ![(1237/2624 : ℚ), (47/85 : ℚ), (673/768 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(775770930887/5000000000000 : ℚ),(62061674471/400000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(309371797577/1000000000000 : ℚ),(3093717975771/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(262558354407/2000000000000 : ℚ),(328197943009/2500000000000 : ℚ)⟩, ⟨(126215628531/625000000000 : ℚ),(2019450056497/10000000000000 : ℚ)⟩, ⟨(1750271366379/2500000000000 : ℚ),(7001085465517/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-20984840480167/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (65753297959129/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-10637240066911/83400000000000 : ℚ), (-7953867544453519/31270000000000000 : ℚ), (-1392054175132191/1690000000000000 : ℚ)]
        pairSlope := ![(1755168782741/3257812500000 : ℚ), (63679260591219/78175000000000 : ℚ), (2288961407091/1320312500000 : ℚ)]
        pairLower := ![(5/16 : ℚ), (149/336 : ℚ), (21/32 : ℚ)]
        pairUpper := ![(1237/2624 : ℚ), (47/85 : ℚ), (673/768 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1498917177153/10000000000000 : ℚ),(749458588577/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2988786270869/10000000000000 : ℚ),(298878627087/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1264346584069/10000000000000 : ℚ),(126434658407/1000000000000 : ℚ)⟩, ⟨(980250489731/5000000000000 : ℚ),(1960500979463/10000000000000 : ℚ)⟩, ⟨(1391003001761/2000000000000 : ℚ),(3477507504403/5000000000000 : ℚ)⟩] }
    )
    (.split 0 (27/32 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-73607041658531/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (206047511680689/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-339606079213237/1590000000000000 : ℚ), (-20521506496401117/53995000000000000 : ℚ), (-8423005964797/10000000000000 : ℚ)]
            pairSlope := ![(36868283833237/49687500000000 : ℚ), (1427510718219617/1349875000000000 : ℚ), (2457313542281/1406250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (701/1328 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(173/328 : ℚ), (53/85 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(432982597991/2000000000000 : ℚ),(541228247489/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3815694660753/10000000000000 : ℚ),(1907847330377/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(890786958719/5000000000000 : ℚ),(1781573917439/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(111107945667/625000000000 : ℚ),(1777727130673/10000000000000 : ℚ)⟩, ⟨(558655069557/2000000000000 : ℚ),(1396637673893/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-29461972756283/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (81599901922297/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-42068862134341/198750000000000 : ℚ), (-1644028175693707/4319600000000000 : ℚ), (-8560339420867/10000000000000 : ℚ)]
            pairSlope := ![(9040017569441/12421875000000 : ℚ), (707276239250617/674937500000000 : ℚ), (247129110077/140625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (701/1328 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(173/328 : ℚ), (53/85 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2104426625447/10000000000000 : ℚ),(263053328181/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3709086451013/10000000000000 : ℚ),(1854543225507/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(431389779671/2500000000000 : ℚ),(345111823737/2000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1721764358359/10000000000000 : ℚ),(43044108959/250000000000 : ℚ)⟩, ⟨(1364038410689/5000000000000 : ℚ),(2728076821379/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-81586650873889/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (219842501165001/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8018585434619531/32184062500000000 : ℚ), (-20521506496401117/53995000000000000 : ℚ), (-950632563782159/910000000000000 : ℚ)]
            pairSlope := ![(328442637931387/402300781250000 : ℚ), (1427510718219617/1349875000000000 : ℚ), (1773402231843/888671875000 : ℚ)]
            pairLower := ![(8923/20608 : ℚ), (701/1328 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(91/164 : ℚ), (53/85 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1199803689321/5000000000000 : ℚ),(2399607378643/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4071157428981/10000000000000 : ℚ),(2035578714491/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1043476391651/10000000000000 : ℚ),(260869097913/2500000000000 : ℚ)⟩, ⟨(890786958719/5000000000000 : ℚ),(1781573917439/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2038606335391/10000000000000 : ℚ),(63706447981/312500000000 : ℚ)⟩, ⟨(558655069557/2000000000000 : ℚ),(1396637673893/5000000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-32718195189271/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (87229160339453/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-796884107821063/3218406250000000 : ℚ), (-1644028175693707/4319600000000000 : ℚ), (-969919270181639/910000000000000 : ℚ)]
            pairSlope := ![(3230326115610601/4023007812500000 : ℚ), (707276239250617/674937500000000 : ℚ), (3580768035627/1777343750000 : ℚ)]
            pairLower := ![(8923/20608 : ℚ), (701/1328 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(91/164 : ℚ), (53/85 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2337013942089/10000000000000 : ℚ),(233701394209/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3964961833611/10000000000000 : ℚ),(991240458403/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1000705715133/10000000000000 : ℚ),(500352857567/5000000000000 : ℚ)⟩, ⟨(431389779671/2500000000000 : ℚ),(345111823737/2000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(395888824627/2000000000000 : ℚ),(3866101803/19531250000 : ℚ)⟩, ⟨(1364038410689/5000000000000 : ℚ),(2728076821379/10000000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-14212241994747/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (201531238475553/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-84224971115877/396250000000000 : ℚ), (-880623579788291/2418000000000000 : ℚ), (-1247496763557843/1490000000000000 : ℚ)]
            pairSlope := ![(18313163259019/24765625000000 : ℚ), (129660402821341/125937500000000 : ℚ), (40514832528943/23281250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (349/672 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(349/664 : ℚ), (35/57 : ℚ), (457/544 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2090035587461/10000000000000 : ℚ),(1045017793731/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3732059971769/10000000000000 : ℚ),(373205997177/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1705028393247/10000000000000 : ℚ),(53282137289/312500000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(1761062780487/10000000000000 : ℚ),(220132847561/1250000000000 : ℚ)⟩, ⟨(334989830003/1250000000000 : ℚ),(107196745601/400000000000 : ℚ)⟩, ⟨(3123393594743/5000000000000 : ℚ),(6246787189487/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-28424443453837/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (79759339367389/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-333835621867391/1585000000000000 : ℚ), (-4405833831505259/12090000000000000 : ℚ), (-316920991295727/372500000000000 : ℚ)]
            pairSlope := ![(35918902514709/49531250000000 : ℚ), (6419118238099/6296875000000 : ℚ), (1629604676931/931250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (349/672 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(349/664 : ℚ), (35/57 : ℚ), (457/544 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1015158694779/5000000000000 : ℚ),(2030317389559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3625424516699/10000000000000 : ℚ),(36254245167/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(103129862943/625000000000 : ℚ),(1650077807089/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1705327148001/10000000000000 : ℚ),(852663574001/5000000000000 : ℚ)⟩, ⟨(653839686287/2500000000000 : ℚ),(2615358745149/10000000000000 : ℚ)⟩, ⟨(6192593549057/10000000000000 : ℚ),(3096296774529/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-15698935409551/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (214559211551949/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21345647550443929/86835000000000000 : ℚ), (-880623579788291/2418000000000000 : ℚ), (-1313923527032997/1262500000000000 : ℚ)]
            pairSlope := ![(3293914437460589/4070390625000000 : ℚ), (129660402821341/125937500000000 : ℚ), (39266163139117/19726562500000 : ℚ)]
            pairLower := ![(2265/5248 : ℚ), (349/672 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(183/332 : ℚ), (35/57 : ℚ), (243/272 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2308666971991/10000000000000 : ℚ),(288583371499/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3973318732443/10000000000000 : ℚ),(993329683111/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(103442933001/1000000000000 : ℚ),(1034429330011/10000000000000 : ℚ)⟩, ⟨(1705028393247/10000000000000 : ℚ),(53282137289/312500000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2002373625473/10000000000000 : ℚ),(1001186812737/5000000000000 : ℚ)⟩, ⟨(334989830003/1250000000000 : ℚ),(107196745601/400000000000 : ℚ)⟩, ⟨(7375660156859/10000000000000 : ℚ),(368783007843/500000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-402633299/1024000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (85071968047319/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-7069246597264531/28945000000000000 : ℚ), (-4405833831505259/12090000000000000 : ℚ), (-2680963128508817/2525000000000000 : ℚ)]
            pairSlope := ![(179933214091153/226132812500000 : ℚ), (6419118238099/6296875000000 : ℚ), (39639109030181/19726562500000 : ℚ)]
            pairLower := ![(2265/5248 : ℚ), (349/672 : ℚ), (199/256 : ℚ)]
            pairUpper := ![(183/332 : ℚ), (35/57 : ℚ), (243/272 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89873504241/400000000000 : ℚ),(1123418803013/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1933453819257/5000000000000 : ℚ),(773381527703/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(991869520651/10000000000000 : ℚ),(247967380163/2500000000000 : ℚ)⟩, ⟨(103129862943/625000000000 : ℚ),(1650077807089/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1943617347169/10000000000000 : ℚ),(194361734717/1000000000000 : ℚ)⟩, ⟨(653839686287/2500000000000 : ℚ),(2615358745149/10000000000000 : ℚ)⟩, ⟨(7334200295869/10000000000000 : ℚ),(733420029587/1000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 0 cell1100Proof cell1101Proof

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (13/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (13/16 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-76376617644453/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (210895493545071/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-149232156559237/715600000000000 : ℚ), (-1481331110887499/5165000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
        pairSlope := ![(51933028751541/69882812500000 : ℚ), (2242982879459/2521972656250 : ℚ), (1995107619243/859375000000 : ℚ)]
        pairLower := ![(955/2528 : ℚ), (19/41 : ℚ), (53/64 : ℚ)]
        pairUpper := ![(71/128 : ℚ), (129/224 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(561592776797/2500000000000 : ℚ),(2246371107189/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1952736051343/5000000000000 : ℚ),(3905472102687/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(360978237107/5000000000000 : ℚ),(144391294843/2000000000000 : ℚ)⟩, ⟨(250696519813/2000000000000 : ℚ),(626741299533/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(2253837332761/10000000000000 : ℚ),(1126918666381/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-30591441263149/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (83576969385349/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-3697265660661801/17890000000000000 : ℚ), (-2951726420553873/10330000000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
        pairSlope := ![(3184484146653/4367675781250 : ℚ), (141535094188943/161406250000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
        pairLower := ![(955/2528 : ℚ), (19/41 : ℚ), (53/64 : ℚ)]
        pairUpper := ![(71/128 : ℚ), (129/224 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1092551473683/5000000000000 : ℚ),(2185102947367/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3798953153879/10000000000000 : ℚ),(94973828847/250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(68765773181/1000000000000 : ℚ),(687657731811/10000000000000 : ℚ)⟩, ⟨(603096490107/5000000000000 : ℚ),(241238596043/2000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(274062532099/1250000000000 : ℚ),(2192500256793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 1 (3/8 : ℚ)
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-101275597318513/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (251898093012123/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-31506666400999937/100410000000000000 : ℚ), (-946697609633911/2290000000000000 : ℚ), (-5705634846641/4082031250000 : ℚ)]
          pairSlope := ![(371818459469821/392226562500000 : ℚ), (1276576976682189/1145000000000000 : ℚ), (9787666096641/4082031250000 : ℚ)]
          pairLower := ![(2339/5056 : ℚ), (91/167 : ℚ), (1327/1536 : ℚ)]
          pairUpper := ![(8/13 : ℚ), (9/14 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1489347019389/5000000000000 : ℚ),(2978694038779/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72887179691/156250000000 : ℚ),(186591180009/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(623839007613/5000000000000 : ℚ),(1247678015227/10000000000000 : ℚ)⟩, ⟨(970615654463/5000000000000 : ℚ),(1941231308927/10000000000000 : ℚ)⟩, ⟨(1684361158613/2500000000000 : ℚ),(6737444634453/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1347925588859/5000000000000 : ℚ),(2695851177719/10000000000000 : ℚ)⟩, ⟨(3033256096507/10000000000000 : ℚ),(758314024127/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-40776849732707/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (100349113338397/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6289758315145477/20082000000000000 : ℚ), (-4747517510033/11450000000000 : ℚ), (-2926454682157/2041015625000 : ℚ)]
          pairSlope := ![(91832548052401/98056640625000 : ℚ), (1266955052162359/1145000000000000 : ℚ), (4967470307157/2041015625000 : ℚ)]
          pairLower := ![(2339/5056 : ℚ), (91/167 : ℚ), (1327/1536 : ℚ)]
          pairUpper := ![(8/13 : ℚ), (9/14 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2912632123763/10000000000000 : ℚ),(728158030941/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4561323333563/10000000000000 : ℚ),(1140330833391/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(120050419083/1000000000000 : ℚ),(1200504190831/10000000000000 : ℚ)⟩, ⟨(376637474353/2000000000000 : ℚ),(941593685883/5000000000000 : ℚ)⟩, ⟨(6688353128561/10000000000000 : ℚ),(3344176564281/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1315598136719/5000000000000 : ℚ),(2631196273439/10000000000000 : ℚ)⟩, ⟨(741745314319/2500000000000 : ℚ),(2966981257277/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (25/32 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-102340258442357/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (253562173661241/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10260437083820459/31270000000000000 : ℚ), (-19134067130335409/47090000000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(238134271970189/244296875000000 : ℚ), (3242656388845053/2943125000000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(9553/20288 : ℚ), (707/1296 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (26/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(752501900311/2500000000000 : ℚ),(602001520249/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4695595808541/10000000000000 : ℚ),(2347797904271/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40896061369/312500000000 : ℚ),(1308673963809/10000000000000 : ℚ)⟩, ⟨(1947147776797/10000000000000 : ℚ),(973573888399/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(292355740909/1000000000000 : ℚ),(2923557409091/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-41213497566441/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (101031600139987/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10249998735620731/31270000000000000 : ℚ), (-564239198766207/1385000000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(117725862577087/122148437500000 : ℚ), (189237612871737/173125000000000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(9553/20288 : ℚ), (707/1296 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(5/8 : ℚ), (26/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367977656843/1250000000000 : ℚ),(588764250949/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1148086365227/2500000000000 : ℚ),(4592345460909/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(630153704331/5000000000000 : ℚ),(1260307408663/10000000000000 : ℚ)⟩, ⟨(236129173353/1250000000000 : ℚ),(75561335473/400000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(2857729387673/10000000000000 : ℚ),(1428864693837/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-98195299161093/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (247046641941879/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-40001157928823863/125347000000000000 : ℚ), (-469939458457389/1205000000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(3750056005621401/3917093750000000 : ℚ), (323496422488747/301250000000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(4813/10304 : ℚ), (22/41 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(50/81 : ℚ), (207/331 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(722024258537/2500000000000 : ℚ),(2888097034149/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2287468906869/5000000000000 : ℚ),(4574937813739/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80036308369/625000000000 : ℚ),(256116186781/2000000000000 : ℚ)⟩, ⟨(1862193580053/10000000000000 : ℚ),(931096790027/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2718375583709/10000000000000 : ℚ),(271837558371/1000000000000 : ℚ)⟩, ⟨(2815686830333/10000000000000 : ℚ),(1407843415167/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-39514013646153/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (98360155182377/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19969663462261513/62673500000000000 : ℚ), (-2354066263210079/6025000000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(1852907221016649/1958546875000000 : ℚ), (1603497321091243/1506250000000000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(4813/10304 : ℚ), (22/41 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(50/81 : ℚ), (207/331 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352803693269/1250000000000 : ℚ),(2822429546153/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4470916144653/10000000000000 : ℚ),(2235458072327/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1232757155529/10000000000000 : ℚ),(123275715553/1000000000000 : ℚ)⟩, ⟨(1805122860617/10000000000000 : ℚ),(902561430309/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2653589316419/10000000000000 : ℚ),(132679465821/500000000000 : ℚ)⟩, ⟨(2750372184081/10000000000000 : ℚ),(1375186092041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.split 0 (27/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-14058364003023/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (200154613409919/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-33697427568808347/171275000000000000 : ℚ), (-14808789875465081/56230000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
          pairSlope := ![(1909998631078489/2676171875000000 : ℚ), (147869241434013/175718750000000 : ℚ), (1995107619243/859375000000 : ℚ)]
          pairLower := ![(1929/5152 : ℚ), (301/664 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(22/41 : ℚ), (47/85 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2067406471031/10000000000000 : ℚ),(258425808879/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1853283457499/5000000000000 : ℚ),(3706566914999/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(704794015697/10000000000000 : ℚ),(352397007849/5000000000000 : ℚ)⟩, ⟨(147633779079/1250000000000 : ℚ),(1181070232633/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1862193580053/10000000000000 : ℚ),(931096790027/5000000000000 : ℚ)⟩, ⟨(126215628531/625000000000 : ℚ),(2019450056497/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-5622204053737/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (79198549382073/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-33355111695493973/171275000000000000 : ℚ), (-14730198310496103/56230000000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
          pairSlope := ![(3743134223181647/5352343750000000 : ℚ), (1164413884059259/1405750000000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
          pairLower := ![(1929/5152 : ℚ), (301/664 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(22/41 : ℚ), (47/85 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200793001919/1000000000000 : ℚ),(2007930019191/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3599934062821/10000000000000 : ℚ),(1799967031411/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(671011597723/10000000000000 : ℚ),(167752899431/2500000000000 : ℚ)⟩, ⟨(1135260806493/10000000000000 : ℚ),(567630403247/5000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1805122860617/10000000000000 : ℚ),(902561430309/5000000000000 : ℚ)⟩, ⟨(980250489731/5000000000000 : ℚ),(1960500979463/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-62445388734613/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (185780386496853/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-96231836487101623/550010000000000000 : ℚ), (-82056262104743/330000000000000 : ℚ), (-5707646316284071/4725000000000000 : ℚ)]
            pairSlope := ![(282243910572071/429695312500000 : ℚ), (1116096547559/1375000000000 : ℚ), (40317309509903/18457031250000 : ℚ)]
            pairLower := ![(487/1312 : ℚ), (149/336 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(5285/10624 : ℚ), (13/24 : ℚ), (8153/8704 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459157270107/2500000000000 : ℚ),(1836629080429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3440377527719/10000000000000 : ℚ),(86009438193/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86063073907/1250000000000 : ℚ),(688504591257/10000000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(758950959413/5000000000000 : ℚ),(1517901918827/10000000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(1047673900409/1250000000000 : ℚ),(8381391203273/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-24918406130727/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (73349904166011/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-47511986470061499/275005000000000000 : ℚ), (-81534239045959/330000000000000 : ℚ), (-11677930243038919/9450000000000000 : ℚ)]
            pairSlope := ![(2758485107155857/4296953125000000 : ℚ), (5487209814569/6875000000000 : ℚ), (40811027718151/18457031250000 : ℚ)]
            pairLower := ![(487/1312 : ℚ), (149/336 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(5285/10624 : ℚ), (13/24 : ℚ), (8153/8704 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1779886152193/10000000000000 : ℚ),(889943076097/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3334086553/10000000000 : ℚ),(3334086553001/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(655219172597/10000000000000 : ℚ),(327609586299/5000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(183227885377/1250000000000 : ℚ),(1465823083017/10000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(8354030180791/10000000000000 : ℚ),(1044253772599/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-271397892979959/200000000000000 : ℚ), (-17/10 : ℚ), (-70530491260659/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (468565564200633/200000000000000 : ℚ), (27/10 : ℚ), (200582248498281/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-58207428828802251/277310000000000000 : ℚ), (-82056262104743/330000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(318538415694157/433296875000000 : ℚ), (1116096547559/1375000000000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(1051/2624 : ℚ), (149/336 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(701/1328 : ℚ), (13/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(7982290969997/10000000000000 : ℚ),(3991145484999/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2074426213547/10000000000000 : ℚ),(518606553387/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(8677140077789/10000000000000 : ℚ),(867714007779/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3714486083301/10000000000000 : ℚ),(1857243041651/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(105690269031/1250000000000 : ℚ),(845522152249/10000000000000 : ℚ)⟩, ⟨(1112978758433/10000000000000 : ℚ),(556489379217/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(890786958719/5000000000000 : ℚ),(1781573917439/10000000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-111286667505423/80000000000000 : ℚ), (-7/4 : ℚ), (-28208240015939/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (38020413187163/16000000000000 : ℚ), (11/4 : ℚ), (79372741186541/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-57667810814801353/277310000000000000 : ℚ), (-81534239045959/330000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(780857804119969/1083242187500000 : ℚ), (5487209814569/6875000000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(1051/2624 : ℚ), (149/336 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(701/1328 : ℚ), (13/24 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(7949047678957/10000000000000 : ℚ),(3974523839479/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2014874286851/10000000000000 : ℚ),(503718571713/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4320501498541/5000000000000 : ℚ),(8641002997083/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(721570374423/2000000000000 : ℚ),(901962968029/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(50482046437/625000000000 : ℚ),(807712742993/10000000000000 : ℚ)⟩, ⟨(1068634584627/10000000000000 : ℚ),(267158646157/2500000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(431389779671/2500000000000 : ℚ),(345111823737/2000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (27/32 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-90090140522063/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (234003497648697/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-74630767583548301/258955000000000000 : ℚ), (-20521506496401117/53995000000000000 : ℚ), (-235746641478089/185000000000000 : ℚ)]
            pairSlope := ![(904050020805491/1011542968750000 : ℚ), (1427510718219617/1349875000000000 : ℚ), (6525308203617/2890625000000 : ℚ)]
            pairLower := ![(4737/10304 : ℚ), (701/1328 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(191/328 : ℚ), (53/85 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2649710015353/10000000000000 : ℚ),(1324855007677/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(866679620921/2000000000000 : ℚ),(2166699052303/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1226714062113/10000000000000 : ℚ),(613357031057/5000000000000 : ℚ)⟩, ⟨(890786958719/5000000000000 : ℚ),(1781573917439/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(2322366261241/10000000000000 : ℚ),(1161183130621/5000000000000 : ℚ)⟩, ⟨(558655069557/2000000000000 : ℚ),(1396637673893/5000000000000 : ℚ)⟩, ⟨(8655246281513/10000000000000 : ℚ),(4327623140757/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-36194690795029/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (93018591218861/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-148731309922099181/517910000000000000 : ℚ), (-1644028175693707/4319600000000000 : ℚ), (-482808771441099/370000000000000 : ℚ)]
            pairSlope := ![(3566042086917849/4046171875000000 : ℚ), (707276239250617/674937500000000 : ℚ), (1322303664237/578125000000 : ℚ)]
            pairLower := ![(4737/10304 : ℚ), (701/1328 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(191/328 : ℚ), (53/85 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1292667528393/5000000000000 : ℚ),(2585335056787/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169124711307/400000000000 : ℚ),(1057029445669/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(589981270517/5000000000000 : ℚ),(235992508207/2000000000000 : ℚ)⟩, ⟨(431389779671/2500000000000 : ℚ),(345111823737/2000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(565104412483/2500000000000 : ℚ),(2260417649933/10000000000000 : ℚ)⟩, ⟨(1364038410689/5000000000000 : ℚ),(2728076821379/10000000000000 : ℚ)⟩, ⟨(2158032330153/2500000000000 : ℚ),(8632129320613/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-99131152062687/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (248526490115889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4595893136523253/13890000000000000 : ℚ), (-20521506496401117/53995000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
            pairSlope := ![(16513462683361/16955566406250 : ℚ), (1427510718219617/1349875000000000 : ℚ), (187968964937/74218750000 : ℚ)]
            pairLower := ![(10025/20608 : ℚ), (701/1328 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(25/41 : ℚ), (53/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2915622119489/10000000000000 : ℚ),(291562211949/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4602342409553/10000000000000 : ℚ),(2301171204777/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(714498054331/5000000000000 : ℚ),(1428996108663/10000000000000 : ℚ)⟩, ⟨(890786958719/5000000000000 : ℚ),(1781573917439/10000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1314896636971/5000000000000 : ℚ),(2629793273943/10000000000000 : ℚ)⟩, ⟨(558655069557/2000000000000 : ℚ),(1396637673893/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-39897610620291/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (98966730480277/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13773499995873989/41670000000000000 : ℚ), (-1644028175693707/4319600000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(7836163637875979/8138671875000000 : ℚ), (707276239250617/674937500000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(10025/20608 : ℚ), (701/1328 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(25/41 : ℚ), (53/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2849829330019/10000000000000 : ℚ),(142491466501/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4498487749103/10000000000000 : ℚ),(281155484319/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1378426053049/10000000000000 : ℚ),(27568521061/200000000000 : ℚ)⟩, ⟨(431389779671/2500000000000 : ℚ),(345111823737/2000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(641385926907/2500000000000 : ℚ),(2565543707629/10000000000000 : ℚ)⟩, ⟨(1364038410689/5000000000000 : ℚ),(2728076821379/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-86399678738133/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (227921366772657/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-73663942409785489/261070000000000000 : ℚ), (-880623579788291/2418000000000000 : ℚ), (-438858980016311/345000000000000 : ℚ)]
            pairSlope := ![(56191198207901/63737792968750 : ℚ), (129660402821341/125937500000000 : ℚ), (12154567566733/5390625000000 : ℚ)]
            pairLower := ![(1199/2624 : ℚ), (349/672 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(383/664 : ℚ), (35/57 : ℚ), (515/544 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(635291755427/2500000000000 : ℚ),(2541167021709/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(844153210269/2000000000000 : ℚ),(2110383025673/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12067281711/100000000000 : ℚ),(1206728171101/10000000000000 : ℚ)⟩, ⟨(1705028393247/10000000000000 : ℚ),(53282137289/312500000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(565878096647/2500000000000 : ℚ),(2263512386589/10000000000000 : ℚ)⟩, ⟨(334989830003/1250000000000 : ℚ),(107196745601/400000000000 : ℚ)⟩, ⟨(8625067235221/10000000000000 : ℚ),(4312533617611/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-34685131292823/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (90530737444697/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-73372817083651503/261070000000000000 : ℚ), (-4405833831505259/12090000000000000 : ℚ), (-26962550779439/20700000000000 : ℚ)]
            pairSlope := ![(141796391740107/163168750000000 : ℚ), (6419118238099/6296875000000 : ℚ), (18472069188757/8085937500000 : ℚ)]
            pairLower := ![(1199/2624 : ℚ), (349/672 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(383/664 : ℚ), (35/57 : ℚ), (515/544 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2477509378057/10000000000000 : ℚ),(1238754689029/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4115033520213/10000000000000 : ℚ),(2057516760107/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(232077060349/2000000000000 : ℚ),(580192650873/5000000000000 : ℚ)⟩, ⟨(103129862943/625000000000 : ℚ),(1650077807089/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(220208668097/1000000000000 : ℚ),(2202086680971/10000000000000 : ℚ)⟩, ⟨(653839686287/2500000000000 : ℚ),(2615358745149/10000000000000 : ℚ)⟩, ⟨(8601474490659/10000000000000 : ℚ),(430073724533/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-449334358643/320000000000 : ℚ), (-17/10 : ℚ), (-18957618634357/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (95751605837331/40000000000000 : ℚ), (27/10 : ℚ), (48322831845573/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8416678173476381/26163500000000000 : ℚ), (-880623579788291/2418000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
            pairSlope := ![(3910234095010499/4088046875000000 : ℚ), (129660402821341/125937500000000 : ℚ), (187968964937/74218750000 : ℚ)]
            pairLower := ![(2531/5248 : ℚ), (349/672 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(50/83 : ℚ), (35/57 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(8259822769171/10000000000000 : ℚ),(2064955692293/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1393942546643/5000000000000 : ℚ),(2787885093287/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4432944714691/5000000000000 : ℚ),(8865889429383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4474336281997/10000000000000 : ℚ),(2237168140999/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(698032213053/5000000000000 : ℚ),(1396064426107/10000000000000 : ℚ)⟩, ⟨(1705028393247/10000000000000 : ℚ),(53282137289/312500000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2545119405539/10000000000000 : ℚ),(127255970277/500000000000 : ℚ)⟩, ⟨(334989830003/1250000000000 : ℚ),(107196745601/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-115228838794871/80000000000000 : ℚ), (-7/4 : ℚ), (-7623601967483/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (194360233630607/80000000000000 : ℚ), (11/4 : ℚ), (96134354576887/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-168071330422932407/523270000000000000 : ℚ), (-4405833831505259/12090000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(1931807726398311/2044023437500000 : ℚ), (6419118238099/6296875000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(2531/5248 : ℚ), (349/672 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(50/83 : ℚ), (35/57 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(8230631342489/10000000000000 : ℚ),(823063134249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(544542997677/2000000000000 : ℚ),(1361357494193/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(4417278037059/5000000000000 : ℚ),(8834556074119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2184871694929/5000000000000 : ℚ),(4369743389859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(336519616521/2500000000000 : ℚ),(269215693217/2000000000000 : ℚ)⟩, ⟨(103129862943/625000000000 : ℚ),(1650077807089/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1240717083879/5000000000000 : ℚ),(2481434167759/10000000000000 : ℚ)⟩, ⟨(653839686287/2500000000000 : ℚ),(2615358745149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,1/8,0] : Fin 4 → ℝ) i) ((![7/8,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![7/8,1/2,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![7/8,1/2,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart052
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,1/2,-5/8,1/2] : Fin 4 → ℝ) i) ((![7/8,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![7/8,0,-5/8,0] : Fin 4 → ℝ) i) ((![1,1,-1/4,1/2] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![3/4,0,1/8,0] : Fin 4 → ℝ) i) ((![7/8,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart012.checkedPacket, HlawkaHalfFarEta12CoverPart013.checkedPacket, HlawkaHalfFarEta12CoverPart052.checkedPacket⟩

#print axioms solution
